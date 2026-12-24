# Articulation points and bridges via depth-first search

A depth-first search of a connected undirected graph directs its edges into a palm tree: the tree arcs form a spanning tree, and every other edge, a frond, leads from a vertex to one of its ancestors. The value LOWPT of a vertex, the lowest-numbered vertex reachable from it by tree arcs followed by at most one frond, locates the articulation points, and Tarjan's biconnectivity algorithm computes these values within one search, in linear time and space. Most pages follow Tarjan's paper; the test for the start vertex and the two pages on bridges follow Erickson's book.

- [Depth-first search of a connected undirected graph](depth-first-search-of-undirected-graph.md)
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
- [The root of a depth-first search is an articulation point iff at least two tree arcs leave it](root-is-articulation-point-iff-two-tree-arcs.md)
- [Recurrence for LOWPT](lowpt-recurrence.md)
- [Tarjan's biconnectivity algorithm](biconnectivity-algorithm.md)
- [The biconnectivity algorithm runs in linear time and space](biconnectivity-algorithm-linear-time.md)
- [Every bridge of a connected graph is an edge of every spanning tree](every-bridge-is-in-every-spanning-tree.md)
- [A tree edge is a bridge iff it is the only edge leaving its subtree](tree-edge-is-bridge-iff-only-edge-leaving-subtree.md)
- [Articulation points, bridges and biconnected components in linear time](articulation-points-bridges-and-components-in-linear-time.md)

## Sources

R. E. Tarjan, "Depth-first search and linear graph algorithms", SIAM Journal on Computing 1(2) (1972), 146–160, §§1–3.

T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, Introduction to Algorithms, 4th ed., MIT Press, 2022.

J. Erickson, Algorithms, 1st paperback edition, 2019, Chapter 6, Exercises 4 and 5, pp. 245–246.
