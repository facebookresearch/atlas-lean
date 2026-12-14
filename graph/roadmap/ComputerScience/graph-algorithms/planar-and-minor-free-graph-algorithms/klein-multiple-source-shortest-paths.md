# Klein's multiple-source shortest paths in planar graphs

Klein's multiple-source shortest-path algorithm computes, for a planar graph with nonnegative lengths and a chosen face, an implicit representation of the shortest-path trees rooted at all vertices of that face in $O(n \log n)$ time, answering distance queries from face vertices in $O(\log n)$ time.

**Theorem (Klein, 2005).** Let $G$ be a directed graph with $n$ vertices and no parallel arcs, given by a combinatorial embedding in the plane (so $G$ has $O(n)$ arcs), with nonnegative real arc lengths, and let $f$ be a face whose boundary walk visits the vertex occurrences $u_1, \dots, u_k$ in order (a vertex may occur several times on the walk). Assume every vertex is reachable from every boundary vertex of $f$ (otherwise distances $\infty$ are reported for unreachable pairs after adding arcs of a sufficiently large length). There is a deterministic algorithm, counting additions and comparisons of lengths at unit cost, that in $O(n \log n)$ time computes a data structure from which, for every boundary vertex $u_i$ of $f$ and every vertex $v$ of $G$, the distance $d_G(u_i, v)$ is returned in $O(\log n)$ time. The algorithm moves the root of a shortest-path tree along the boundary walk of $f$, resolving ties by maintaining the leftmost shortest-path tree as in the source, and performs $O(n)$ edge exchanges (pivots) in total over all roots.

## Expansion

Start with a shortest-path tree rooted at $u_1$, computed by Dijkstra's algorithm. As the root moves from $u_i$ to $u_{i+1}$ along the boundary of $f$, the tree changes by a sequence of pivots, each replacing a tree arc by a non-tree arc whose reduced length becomes negative. Tree–cotree duality: for a spanning tree of the underlying undirected plane graph, the duals of the edges not in the tree form a spanning tree of the dual graph; this is a statement about edges of the underlying graph, not about every non-tree dart of a bidirected representation. The pivot bound: when shortest paths from the boundary vertices are unique, the boundary occurrences whose shortest-path tree contains a given dart form a cyclic interval of the boundary walk, by a non-crossing argument in the disk. A single traversal from $u_1$ may start inside such an interval, so the dart can be present, then absent, then present again (for example, in a boundary triangle with edge lengths $1, 1, 3$); "never re-enters" is false, but each dart enters and leaves the tree a constant number of times. Summing over the $O(n)$ darts gives $O(n)$ pivots. With ties, Klein maintains leftmost shortest-path trees, for which the same constant bound holds. Each pivot is found and performed with dynamic trees maintaining the primal tree and the dual co-tree with lazy length offsets in $O(\log n)$ amortized time, and a persistent representation (after reducing to bounded degree) supports the distance queries.

Key unstated prerequisites needed before this node is ready for formalization:

- Plane embeddings, faces with repeated boundary occurrences, and tree–cotree duality for edges of the underlying graph.
- Correctness of Dijkstra's algorithm for the initial shortest-path tree.
- The cyclic-interval lemma for unique shortest paths and the resulting constant bound on entries and exits of each dart, and the leftmost-tree handling of ties.
- Link-cut trees with path-aggregate queries and updates in logarithmic amortized time, and persistence.

## Depends on

- [Planarity by forbidden minors](../../../GraphTheory/graph-coloring/part-01/four-color-theorem/is-planar.md)

## Proof depends on

- [Planarity by forbidden minors](../../../GraphTheory/graph-coloring/part-01/four-color-theorem/is-planar.md)
- [Dijkstra's algorithm with a Fibonacci heap in O(m + n log n) word-RAM time](../shortest-paths/dijkstra-priority-queue-costs/dijkstra-fibonacci-heap-word-ram.md)
- [Link-cut trees take logarithmic amortized time](../../data-structures/disjoint-sets-and-dynamic-trees/link-cut-tree/link-cut-trees-take-logarithmic-amortized-time.md)

## Sources

- P. N. Klein, "Multiple-source shortest paths in planar graphs", Proceedings of the Sixteenth Annual ACM-SIAM Symposium on Discrete Algorithms (SODA 2005), 146–155, [zbMATH 1297.05059](https://zbmath.org/?q=an:1297.05059) (main theorem, stated in the introduction; leftmost shortest-path trees for ties).
- S. Cabello, E. W. Chambers and J. Erickson, "Multiple-source shortest paths in embedded graphs", SIAM Journal on Computing 42(4) (2013), 1542–1571, [https://doi.org/10.1137/120864271](https://doi.org/10.1137/120864271) (the planar case with unique shortest paths: each edge enters and leaves the shortest-path tree a constant number of times as the root moves along the face, discussed before their genus-$g$ bound of $O(g)$ entries and exits per edge).
