#pragma once
#include <boost/graph/dijkstra_shortest_paths_no_color_map.hpp>
#include <boost/graph/filtered_graph.hpp>
#include <boost/property_map/property_map.hpp>
#include <queue>

#include "lanelet2_routing/Exceptions.h"
#include "lanelet2_routing/internal/Graph.h"
#include "lanelet2_routing/internal/GraphUtils.h"

namespace lanelet {
namespace routing {
namespace internal {

//! This object carries the required information for the graph neighbourhood search
struct VertexVisitInformation {
  RoutingGraphGraph::Vertex vertex{};
  RoutingGraphGraph::Vertex predecessor{};
  double cost{};
  size_t length{};
  size_t numLaneChanges{};
};

struct VertexState {
  RoutingGraphGraph::Vertex predecessor{};  //!< The vertex this refers to
  double cost{};                            //!< Current accumulated cost
  size_t length{};                          //!< Number of vertices to this vertex (including this one)
  size_t numLaneChanges{};                  //!< Required lane changes along the shortest path in order to get here
  bool predicate{true};                     //!< False if disabled by predicate
  bool isLeaf{true};                        //!< True if it has no successor that is on the shortest path
};

template <typename VertexT>
using DijkstraSearchMap = std::map<VertexT, VertexState>;

template <typename VertexT>
struct DijkstraCostMap {
  using key_type = VertexT;                             // NOLINT
  using value_type = double;                            // NOLINT
  using reference = void;                               // NOLINT
  using category = boost::read_write_property_map_tag;  // NOLINT
  DijkstraSearchMap<VertexT>* map{};
};

template <typename VertexT>
inline typename DijkstraCostMap<VertexT>::value_type get(const DijkstraCostMap<VertexT>& map, VertexT key) {
  auto val = map.map->find(key);
  if (val != map.map->end()) {
    return val->second.cost;
  }
  return std::numeric_limits<double>::infinity();
}

template <typename VertexT>
inline void put(DijkstraCostMap<VertexT>& map, VertexT key, typename DijkstraCostMap<VertexT>::value_type value) {
  (*map.map)[key].cost = value;
}

template <typename G>
class DijkstraStyleSearch {
 public:
  using VertexType = typename boost::graph_traits<G>::vertex_descriptor;
  using EdgeType = typename boost::graph_traits<G>::edge_descriptor;
  using DijkstraSearchMapType = DijkstraSearchMap<VertexType>;
  using VisitCallback = std::function<bool(const VertexVisitInformation&)>;

 private:
  class LeafFilter {
   public:
    LeafFilter() = default;
    LeafFilter(const DijkstraSearchMapType& m, const G& g) : m_{&m}, g_{&g} {}
    bool operator()(EdgeType e) const { return (*m_).at(boost::source(e, *g_)).predicate; }

   private:
    const DijkstraSearchMapType* m_{};
    const G* g_{};
  };
  using SearchGraph = boost::filtered_graph<G, LeafFilter>;

  template <typename Func>
  class DijkstraStyleVisitor : public boost::default_dijkstra_visitor {
    using FuncT = std::remove_reference_t<Func>;

   public:
    DijkstraStyleVisitor() = default;
    DijkstraStyleVisitor(DijkstraSearchMapType& map, FuncT* cb) : map_{&map}, cb_{cb} {}

    // called whenever a minimal edge is discovered
    void examine_vertex(VertexType v, const SearchGraph& /*g*/) {  // NOLINT
      auto& state = map_->at(v);
      state.predicate =
          ((*cb_)(VertexVisitInformation{v, state.predecessor, state.cost, state.length, state.numLaneChanges}));
      map_->at(state.predecessor).isLeaf = v == state.predecessor;  // necessary for the initial vertex
    }

    void edge_relaxed(EdgeType e, const SearchGraph& g) {  // NOLINT
      // called whenever a shorter path to e is discovered and before "examine vertex" is called
      // cost is automatically updated by the dijkstra algorithm
      auto& predecessor = (*map_).at(boost::source(e, g));
      auto& follower = (*map_)[boost::target(e, g)];
      follower.length = predecessor.length + 1;
      follower.predecessor = boost::source(e, g);
      follower.numLaneChanges = predecessor.numLaneChanges + (g[e].relation != RelationType::Successor);
    }

   private:
    DijkstraSearchMapType* map_{};
    FuncT* cb_{};
  };

 public:
  //! Constructor for the graph search
  explicit DijkstraStyleSearch(const G& graph) : graph_{graph, LeafFilter{vertices_, graph}} {}

  //! Performs the dijkstra style search by calling func whenever the shortest path for a certain vertex is
  //! discovered. Whenever func returns false, the successor edges of this vertex will not be visited.
  template <typename Func>
  void query(VertexType start, Func&& func) {
    vertices_.clear();
    vertices_.emplace(start, VertexState{start, 0., 1, 0, true, true});
    DijkstraStyleVisitor<decltype(func)> visitor{vertices_, &func};
    auto inf = std::numeric_limits<double>::infinity();
    // offering sane defaults seems to have been impossible...
    boost::dijkstra_shortest_paths_no_color_map_no_init(
        graph_, start, boost::dummy_property_map{}, DijkstraCostMap<VertexType>{&vertices_},
        boost::get(&EdgeInfo::routingCost, graph_), boost::get(boost::vertex_index, graph_), std::less<double>{},
        boost::closed_plus<double>{}, inf, 0., visitor);
  }

  //! Returns the result
  const DijkstraSearchMapType& getMap() const { return vertices_; }

 private:
  SearchGraph graph_;
  DijkstraSearchMapType vertices_;
};

// a boost filtered graph
template <typename G>
class ContractionHierarchySearch {
 public:
  using VertexType = typename boost::graph_traits<G>::vertex_descriptor;
  using EdgeType = typename boost::graph_traits<G>::edge_descriptor;
  using Cost = double;
  using Entry = std::pair<Cost, VertexType>;
  using ArcId = unsigned;

  static constexpr ArcId INVALID = std::numeric_limits<ArcId>::max();
  static constexpr Cost INF = std::numeric_limits<Cost>::max();

  struct QueryResult {
    Cost cost;

    std::vector<ArcId> path;
    std::vector<VertexType> vertices;
    std::vector<EdgeType> edges;

    size_t length;
    size_t numLaneChanges;
  };

  ContractionHierarchySearch(const G& graph) : graph_{graph} {
    auto n = boost::num_vertices(graph_);

    incoming.resize(n);
    outgoing.resize(n);

    contracted.resize(n, false);
    rank.resize(n, INVALID);
    order.resize(n);

    auto [first, last] = boost::edges(graph_);
    for (auto it = first; it != last; ++it) {
      auto e = *it;

      auto tail = boost::source(e, graph);
      auto head = boost::target(e, graph);

      addArc(tail, head, graph[e].routingCost, INVALID, INVALID, e);
    }

    build_ch_and_order();
  }

  void print_arcs() const {
    auto [start, end] = boost::vertices(graph_);

    for (auto it = start; it != end; ++it) {
      VertexType v = *it;

      std::cout << "Vertex " << static_cast<char>('A' + v) << " (rank: " << this->rank[v] << ")\n";

      for (ArcId id : outgoing[v]) {
        const Arc& arc = this->arcs[id];

        std::cout << "  Arc " << id << ": " << static_cast<char>('A' + arc.tail) << " -> "
                  << static_cast<char>('A' + arc.head) << " | weight: " << arc.weight;

        if (arc.left != INVALID) {
          std::cout << " | SHORTCUT"
                    << " | left: " << arc.left << " | right: " << arc.right
                    << " | via: " << static_cast<char>('A' + this->arcs[arc.left].head);
        }

        std::cout << '\n';

        if (arc.left != INVALID) {
          assert(arc.left < id);
          assert(arc.right < id);

          const Arc& left = this->arcs[arc.left];
          const Arc& right = this->arcs[arc.right];

          assert(left.tail == arc.tail);
          assert(left.head == right.tail);
          assert(right.head == arc.head);

          assert(left.weight + right.weight == arc.weight);
        }
      }
      std::cout << '\n';
    }
  }

  std::optional<QueryResult> query(VertexType source, VertexType target) const {
    using Queue = std::priority_queue<Entry, std::vector<Entry>, std::greater<Entry>>;

    auto n = outgoing.size();

    Queue forward_queue;
    Queue backward_queue;

    // Distance maps.
    std::vector<Cost> forward_dist(n, INF);
    std::vector<Cost> backward_dist(n, INF);

    // Store the arcs used to reach each vertex.
    std::vector<ArcId> forward_pred(n, INVALID);
    std::vector<ArcId> backward_pred(n, INVALID);

    // Initialize forward search.
    forward_dist[source] = 0;
    forward_queue.push({0, source});

    // Initialize backward search.
    backward_dist[target] = 0;
    backward_queue.push({0, target});

    Cost best_cost = INF;
    VertexType meeting_node = source;

    while (!forward_queue.empty() || !backward_queue.empty()) {
      Cost forward_min = forward_queue.empty() ? INF : forward_queue.top().first;

      Cost backward_min = backward_queue.empty() ? INF : backward_queue.top().first;

      // Neither search can improve the best known path.
      if (forward_min >= best_cost && backward_min >= best_cost) {
        break;
      }

      if (forward_min <= backward_min) {
        /* FORWARD SEARCH */

        auto [cost, u] = forward_queue.top();
        forward_queue.pop();

        if (cost != forward_dist[u]) continue;

        // Check whether the searches meet at u.
        // this returns INF if they do not meet at u
        Cost total = addCost(cost, backward_dist[u]);

        if (total < best_cost) {
          best_cost = total;
          meeting_node = u;
        }

        for (ArcId id : outgoing[u]) {
          const Arc& arc = arcs[id];

          VertexType v = arc.head;

          // Only traverse upward arcs on the upward graph (follow the
          // contraction hierarchy theory)
          if (rank[v] <= rank[u]) continue;

          Cost new_cost = addCost(cost, arc.weight);

          if (new_cost < forward_dist[v]) {
            forward_dist[v] = new_cost;
            forward_pred[v] = id;

            forward_queue.push({new_cost, v});
          }
        }

      } else {
        /* BACKWARD SEARCH */

        auto [cost, u] = backward_queue.top();
        backward_queue.pop();

        if (cost != backward_dist[u]) continue;

        // Check whether the searches meet at u.
        Cost total = addCost(cost, forward_dist[u]);

        if (total < best_cost) {
          best_cost = total;
          meeting_node = u;
        }

        for (ArcId id : incoming[u]) {
          const Arc& arc = arcs[id];

          VertexType v = arc.tail;

          // Traverse downward arcs of the original CH graph
          // in reverse, moving toward higher-ranked vertices.
          if (rank[v] <= rank[u]) continue;

          Cost new_cost = addCost(cost, arc.weight);

          if (new_cost < backward_dist[v]) {
            backward_dist[v] = new_cost;
            backward_pred[v] = id;

            backward_queue.push({new_cost, v});
          }
        }
      }
    }

    // No path exists.
    if (best_cost == INF) return std::nullopt;

    // -----------------------------
    // Reconstruct hierarchical path
    // -----------------------------

    std::vector<ArcId> ch_path;

    VertexType v = meeting_node;

    // Reconstruct forward portion.
    while (v != source) {
      ArcId id = forward_pred[v];

      ch_path.push_back(id);

      v = arcs[id].tail;
    }

    std::reverse(ch_path.begin(), ch_path.end());

    // Reconstruct backward portion.
    v = meeting_node;

    while (v != target) {
      ArcId id = backward_pred[v];

      ch_path.push_back(id);

      v = arcs[id].head;
    }

    /* unpack all shortcuts */
    std::vector<ArcId> original_path;

    for (ArcId id : ch_path) {
      unpackArc(id, original_path);
    }

    // Reconstruct Lanelet2 path information.
    std::vector<VertexType> vertex_path;
    std::vector<EdgeType> edge_path;

    vertex_path.reserve(original_path.size() + 1);
    edge_path.reserve(original_path.size());

    size_t numLaneChanges = 0;

    vertex_path.push_back(source);

    for (ArcId id : original_path) {
      const Arc& arc = arcs[id];

      assert(!arc.isShortcut());
      assert(arc.originalEdge.has_value());
      assert(vertex_path.back() == arc.tail);

      EdgeType e = *arc.originalEdge;

      edge_path.push_back(e);
      vertex_path.push_back(arc.head);

      numLaneChanges += (graph_[e].relation != RelationType::Successor);
    }

    assert(vertex_path.back() == target);

    size_t length = vertex_path.size();

    return QueryResult{best_cost,     std::move(original_path), std::move(vertex_path), std::move(edge_path), length,
                       numLaneChanges};
  }

  template <typename OutVertexT>
  std::vector<OutVertexT> buildCHPath(const QueryResult& result) const {
    std::vector<OutVertexT> path;
    path.reserve(result.vertices.size());

    for (VertexType v : result.vertices) {
      path.push_back(static_cast<OutVertexT>(graph_[v].laneletOrArea));
    }

    return path;
  }

 private:
  struct Arc {
    VertexType tail;
    VertexType head;
    Cost weight;

    ArcId left = INVALID;
    ArcId right = INVALID;

    std::optional<EdgeType> originalEdge = std::nullopt;

    bool isShortcut() const { return left != INVALID; }
  };

  void build_ch_and_order() {
    using QueueEntry = std::pair<unsigned, VertexType>;

    std::priority_queue<QueueEntry, std::vector<QueueEntry>, std::greater<QueueEntry>> queue;

    auto [start, end] = boost::vertices(this->graph_);
    for (auto it = start; it != end; it++) {
      auto v = *it;

      // estimate importance
      queue.push({estimate_node_importance(v), v});
    }

    size_t contracted_node_count = 0;

    while (!queue.empty()) {
      auto [estimated_importance, contracted_node] = queue.top();
      queue.pop();

      // 100% not contracted
      assert(!contracted[contracted_node]);

      rank[contracted_node] = contracted_node_count;
      order[contracted_node_count] = contracted_node;

      contract_node(contracted_node);

      assert(contracted[contracted_node]);

      contracted_node_count++;
    }
  }

  unsigned estimate_node_importance(VertexType node) {
    unsigned level = 0;

    unsigned added_arc_count = 0;
    unsigned added_hop_count = 0;

    for (ArcId in_arc_id : this->incoming[node]) {
      const Arc& in_arc = this->arcs[in_arc_id];
      VertexType in_node = in_arc.tail;

      auto dist = bounded_dijkstra(in_node, node, INF);

      for (ArcId out_arc_id : outgoing[node]) {
        const Arc& out_arc = arcs[out_arc_id];
        VertexType out_node = out_arc.head;

        if (in_node != out_node) {
          Cost p_w = in_arc.weight + out_arc.weight;

          if (dist[out_node] > p_w) {
            ++added_arc_count;
            added_hop_count += 1;
            added_hop_count += 1;
          }
        }
      }
    }

    unsigned removed_arc_count = 1;
    removed_arc_count += boost::in_degree(node, this->graph_);
    removed_arc_count += boost::out_degree(node, this->graph_);

    unsigned removed_hop_count = 1;

    for (ArcId in_arc_id : incoming[node]) {
      const Arc& in_arc = arcs[in_arc_id];
      // removed_hop_count += in_arc.weight;
      removed_hop_count += in_arc.weight;
    }

    for (ArcId out_arc_id : outgoing[node]) {
      const Arc& out_arc = arcs[out_arc_id];
      removed_hop_count += out_arc.weight;
    }

    return 1 + 1000 * level + (1000 * added_arc_count) / removed_arc_count +
           (1000 * added_hop_count) / removed_hop_count;
  }

  void unpackArc(ArcId id, std::vector<ArcId>& result) const {
    const Arc& arc = arcs[id];

    if (arc.left == INVALID) {
      result.push_back(id);
      return;
    }

    unpackArc(arc.left, result);
    unpackArc(arc.right, result);
  }

  static Cost addCost(Cost a, Cost b) {
    if (a == INF || b == INF || a >= INF - b) return INF;

    return a + b;
  }

  ArcId addArc(VertexType tail, VertexType head, Cost weight, ArcId left = INVALID, ArcId right = INVALID,
               std::optional<EdgeType> originalEdge = std::nullopt) {
    ArcId id = arcs.size();

    arcs.push_back({tail, head, weight, left, right, originalEdge});

    outgoing[tail].push_back(id);
    incoming[head].push_back(id);

    return id;
  }

  std::vector<Cost> bounded_dijkstra(VertexType source, VertexType bypass, Cost max_cost) {
    std::priority_queue<Entry, std::vector<Entry>, std::greater<Entry>> queue;

    std::vector<Cost> dist(outgoing.size(), INF);

    dist[source] = 0;
    queue.push({0, source});

    while (!queue.empty()) {
      auto [cost, u] = queue.top();
      queue.pop();

      // ignore outdated queue entries instead of using a visited array
      if (cost != dist[u]) {
        continue;
      }

      if (cost > max_cost) {
        break;
      }

      for (ArcId id : outgoing[u]) {
        const Arc& arc = arcs[id];

        VertexType v = arc.head;

        // bypass graph
        if (contracted[v] || v == bypass) continue;

        Cost new_cost = cost + arc.weight;

        if (new_cost <= max_cost && new_cost < dist[v]) {
          dist[v] = new_cost;
          queue.push({new_cost, v});
        }
      }
    }

    return dist;
  }

  void contract_node(VertexType node_contracted) {
    std::vector<Arc> shortcuts;

    for (ArcId in_arc_id : incoming[node_contracted]) {
      const Arc& in_arc = arcs[in_arc_id];

      VertexType in_node = in_arc.tail;

      // contracted nodes are hidden from the graph, along with all of its
      // connections
      if (contracted[in_node] || in_node == node_contracted) {
        continue;
      }

      Cost p_max = -1;

      // Determine maximum witness search cost.
      for (ArcId out_arc_id : outgoing[node_contracted]) {
        const Arc& out_arc = arcs[out_arc_id];

        VertexType out_node = out_arc.head;

        if (contracted[out_node] || out_node == in_node || out_node == node_contracted) {
          continue;
        }

        Cost p_w = in_arc.weight + out_arc.weight;

        if (p_w == INF) continue;

        p_max = std::max(p_max, p_w);
      }

      if (p_max < 0) continue;

      // One witness search per incoming arc.
      auto dist = bounded_dijkstra(in_node, node_contracted, p_max);

      // Determine which shortcuts are required.
      for (ArcId out_arc_id : outgoing[node_contracted]) {
        const Arc& out_arc = arcs[out_arc_id];

        VertexType out_node = out_arc.head;

        if (contracted[out_node] || out_node == in_node || out_node == node_contracted) {
          continue;
        }

        Cost p_w = in_arc.weight + out_arc.weight;

        if (p_w == INF) continue;

        // No shorter or equally short witness.
        if (dist[out_node] > p_w) {
          shortcuts.push_back({in_node, out_node, p_w, in_arc_id, out_arc_id});
        }
      }
    }

    // Insert shortcuts after all witness searches.
    for (const Arc& shortcut : shortcuts) {
      addArc(shortcut.tail, shortcut.head, shortcut.weight, shortcut.left, shortcut.right);
    }

    contracted[node_contracted] = true;
  }

  std::vector<std::vector<ArcId>> incoming;
  std::vector<std::vector<ArcId>> outgoing;
  std::vector<Arc> arcs;
  std::vector<bool> contracted;
  std::vector<unsigned int> rank;
  std::vector<unsigned int> order;

  const G& graph_;
};

}  // namespace internal
}  // namespace routing
}  // namespace lanelet
