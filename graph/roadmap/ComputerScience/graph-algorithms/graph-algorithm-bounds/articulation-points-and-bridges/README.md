# Articulation points and bridges via depth-first search

A depth-first search of a connected undirected graph directs its edges into a palm tree: the tree arcs form a spanning tree, and every other edge, a frond, leads from a vertex to one of its ancestors. The value LOWPT of a vertex, the lowest-numbered vertex reachable from it by tree arcs followed by at most one frond, locates the articulation points, and Tarjan's biconnectivity algorithm computes these values within one search, in linear time and space. The pages other than the node "Articulation points and bridges via depth-first search" follow Tarjan's paper.

- [Result of the depth-first search from a start vertex](depth-first-search-of-undirected-graph.md)
- [Adjacency structure of a simple graph](adjacency-structure-of-a-simple-graph.md)
- [Directed graph of a state of the search](directed-graph-of-a-search-state.md)
- [The procedure DFS and left-first depth-first search](dfs-procedure-and-left-first-search.md)
- [Palm tree](palm-tree.md)
- [Depth-first search of a connected graph generates a palm tree](dfs-generates-a-palm-tree.md)
- [Depth-first search directs each edge in one and only one direction](dfs-directs-each-edge-once.md)
- [Vertices numbered during a depth-first call are descendants of its vertex](dfs-call-numbers-only-descendants.md)
- [In depth-first search, proper ancestors are numbered first](ancestors-are-numbered-first.md)
- [Depth-first search of an undirected graph takes linear time](dfs-of-undirected-graph-linear-time.md)
- [Articulation point](articulation-point.md)
- [LOWPT of a vertex in a depth-first search](lowpt.md)
- [Paths in a graph pass through a common ancestor in its palm tree](path-contains-common-ancestor.md)
- [A root that is an articulation point has at least two tree arcs](root-articulation-point-has-two-tree-arcs.md)
- [Articulation points from LOWPT values](articulation-point-lowpt-criterion.md)
- [Recurrence for LOWPT](lowpt-recurrence.md)
- [Tarjan's biconnectivity algorithm](biconnectivity-algorithm.md)
- [The biconnectivity algorithm runs in linear time and space](biconnectivity-algorithm-linear-time.md)
- [Articulation points and bridges via depth-first search](articulation-points-and-bridges-via-depth-first.md)

## Sources

R. E. Tarjan, "Depth-first search and linear graph algorithms", SIAM Journal on Computing 1(2) (1972), 146–160, §§1–3.

T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, Introduction to Algorithms, 4th ed., MIT Press, 2022.
