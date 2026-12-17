# Fakcharoenphol–Rao planar negative-weight shortest paths

Fakcharoenphol and Rao showed that single-source shortest paths in planar directed graphs with real arc lengths, possibly negative, can be computed in $O(n \log^{3} n)$ time, using dense distance graphs on separator boundaries and the Monge property of planar distances.

**Theorem (Fakcharoenphol and Rao, 2006).** There is a deterministic algorithm that, given a directed plane graph $G$ with $n$ vertices and no parallel arcs, specified by a combinatorial embedding (so $G$ has $O(n)$ arcs), real arc lengths (possibly negative) and a source vertex $s$, either reports that $G$ contains a directed cycle of negative total length reachable from $s$, or computes $d_G(s, v)$ for every vertex $v$ (with $d_G(s, v) = \infty$ when $v$ is not reachable from $s$) together with a shortest-path tree rooted at $s$ spanning exactly the vertices reachable from $s$, in $O(n \log^{3} n)$ time, counting additions and comparisons of lengths at unit cost. (Parallel arcs, if present, are first reduced to the shortest arc of each ordered pair in time linear in their number.)

## Expansion

The algorithm recursively splits $G$ by a cycle separator with $O(\sqrt{n})$ boundary vertices on a constant number of faces of each piece, computes shortest-path distances recursively inside each piece, and builds for each piece a *dense distance graph*: a complete digraph on its boundary vertices whose arc lengths are the distances inside the piece. The Monge property is used in the following form: if boundary vertices $a, b, c, d$ lie on a common face of a piece in this cyclic order, then any $a$–$c$ path and $b$–$d$ path inside the piece cross, and exchanging their parts at a crossing vertex gives $d(a, c) + d(b, d) \ge d(a, d) + d(b, c)$ (and the symmetric inequality for the other interleaving), with the convention $\infty + x = \infty$. Thus, for boundary vertices on one face split into two intervals of the cyclic order, the matrix of distances from one interval to the other is Monge; distances between vertices on different faces are handled by splitting into a constant number of such matrices. This allows a Dijkstra-like search on the union of dense distance graphs in $O(\sqrt{n} \log^{2} n)$ time per piece by extracting minima from Monge matrices. Negative lengths are handled by computing a feasible price function from the distances to the separator (or detecting a negative cycle), after which reduced lengths are nonnegative; vertices not reached keep distance $\infty$.

Key unstated prerequisites needed before this node is ready for formalization:

- Cycle separators for planar graphs with $O(\sqrt{n})$ boundary vertices lying on $O(1)$ faces, in the combinatorial-embedding model.
- The Monge inequality for distances between boundary vertices of one face in interleaved cyclic positions.
- Feasible price functions and reduced lengths, and Bellman–Ford-style detection of negative cycles.
- Dijkstra's algorithm on nonnegative reduced lengths, with distances $\infty$ for unreachable vertices.

## Depends on

- [Planarity by forbidden minors](../../../GraphTheory/graph-coloring/part-01/four-color-theorem/is-planar.md)

## Proof depends on

- [Planarity by forbidden minors](../../../GraphTheory/graph-coloring/part-01/four-color-theorem/is-planar.md)
- [Dijkstra's algorithm with a Fibonacci heap in O(m + n log n) word-RAM time](../shortest-paths/dijkstra-priority-queue-costs/dijkstra-fibonacci-heap-word-ram.md)
- [Bellman-Ford distances are realized by walks](../shortest-paths/bellman-ford-algorithm/bellman-ford-distance-realized.md)

## Sources

- J. Fakcharoenphol and S. Rao, "Planar graphs, negative weight edges, shortest paths, and near linear time", Journal of Computer and System Sciences 72(5) (2006), 868–889, [https://doi.org/10.1016/j.jcss.2005.05.007](https://doi.org/10.1016/j.jcss.2005.05.007) (main theorem for negative lengths in $O(n \log^3 n)$ time, stated in Section 1; dense distance graphs and the Monge-based search in the body).
