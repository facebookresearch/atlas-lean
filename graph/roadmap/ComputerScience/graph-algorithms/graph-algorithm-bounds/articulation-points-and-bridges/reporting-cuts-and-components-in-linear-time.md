# Reporting articulation points, bridges and biconnected components in linear time

Let $G=(V,E)$ be a finite simple undirected graph, possibly disconnected. The input lists
every vertex once and gives each vertex an ordered list of its neighbors, with each edge
listed once at each end. Run [Tarjan's biconnectivity algorithm](biconnectivity-algorithm.md)
with the following reporting steps. In each search tree, $\mathrm{NUMBER}$ gives the
discovery numbers and [LOWPT](lowpt.md) uses those numbers. The counter continues
across trees, so both numbers in each comparison include the same offset from earlier trees.

Start with all vertices unmarked.

- As each child $v$ returns to its parent $a$, mark $a$ if it is not the root and
  $\mathrm{LOWPT}(v) \ge \mathrm{NUMBER}(a)$. Report the edge $\{a,v\}$ if
  $\mathrm{LOWPT}(v) > \mathrm{NUMBER}(a)$, whether or not $a$ is the root.
- Count the children of each root and mark it if it has at least two. List the marked
  vertices once each after the search.
- Keep the list of edge sets emitted by the algorithm.

The marked vertices are exactly the [articulation points](articulation-point.md).
The reported edges are exactly the
[bridges](../../../../GraphTheory/paths-cycles-connectivity/connectivity-cuts-and-menger/bridges-and-bridgeless-graphs/is-bridge-iff-not-reachable.md),
whose deletion separates their ends. The edge sets list all the
[biconnected components](biconnected-edge-classes.md), each once. An isolated vertex
contributes nothing to any output. All three outputs are empty for the empty graph.

On a random-access machine there are nonnegative constants $k_0,k_1,k_2$, independent of
$G$ and the input order, such that the entire computation, including the output, takes
at most $k_0+k_1|V|+k_2|E|$ steps.

## Depends on

- [Tarjan's biconnectivity algorithm](biconnectivity-algorithm.md)
- [Depth-first search of a connected undirected graph](depth-first-search-of-undirected-graph.md),
  for the search in each connected component
- [LOWPT of a vertex in a depth-first search](lowpt.md)
- [Articulation point](articulation-point.md)
- [An edge is a cut edge iff deleting it separates its ends](../../../../GraphTheory/paths-cycles-connectivity/connectivity-cuts-and-menger/bridges-and-bridgeless-graphs/is-bridge-iff-not-reachable.md)
- [Biconnected components as classes of edges](biconnected-edge-classes.md)

## Proof depends on

- [Whole-graph DFS discovers every vertex](../../traversal-and-connectivity/depth-first-search/mem-dfs-all-preorder.md)
  and [depth-first search discovers each vertex at most once](../../traversal-and-connectivity/depth-first-search/preorder-nodup.md),
  for the outer loop
- [Recurrence for LOWPT](lowpt-recurrence.md), for the comparisons at each return
- [The LOWPT test for a nonroot articulation point](nonroot-articulation-point-iff-lowpt.md)
- [The root test](root-is-articulation-point-iff-two-tree-arcs.md), applied separately in
  each connected component with at least two vertices
- [The strict LOWPT test for a bridge](bridge-iff-lowpt-above-parent.md)
- [Tarjan's biconnectivity algorithm returns the edge classes](biconnectivity-algorithm-correct.md)
- [The biconnectivity algorithm runs in linear time and space](biconnectivity-algorithm-linear-time.md),
  with one scan of each adjacency list, constant extra work per tree edge and one final
  scan of the vertices

## Sources

See [the notes on reporting the three outputs](README.md#reporting-the-three-outputs)
and the [references for this topic](README.md#sources).
