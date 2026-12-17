# Henzinger–Klein–Rao–Subramanian linear-time planar shortest paths

Henzinger, Klein, Rao and Subramanian showed that single-source shortest paths in planar directed graphs with nonnegative lengths can be computed in linear time, by running a Dijkstra-like search over a recursive division of the graph into regions with small boundaries.

**Theorem (Henzinger, Klein, Rao and Subramanian, 1997).** There is a deterministic algorithm that, given a directed planar graph $G$ with $n$ vertices and no parallel arcs, given by adjacency lists (so $G$ has $O(n)$ arcs), nonnegative real arc lengths and a source vertex $s$, computes the distances $d_G(s, v)$ for all vertices $v$ ($\infty$ for vertices not reachable from $s$), together with a shortest-path tree rooted at $s$ spanning the vertices reachable from $s$, in $O(n)$ time, on a RAM in which lengths are added and compared in constant time; a recursive division of $G$ is computed within this bound. If parallel arcs are allowed, the input has $m$ arcs and the time is $O(m + n)$, which is optimal since every arc must be examined. This differs from Thorup's linear-time bound for undirected graphs with integer weights, which concerns a different graph and weight model.

## Expansion

The algorithm first transforms $G$ to have maximum degree $3$ while preserving planarity and distances, then computes a recursive division: a hierarchy of regions, each region at level $i$ having $r_i$ vertices and $O(\sqrt{r_i})$ boundary vertices, obtained by repeated application of the planar separator theorem; a linear-time construction exists. The search keeps a priority queue per region and processes regions in a carefully limited way: at each level it performs a bounded number of relaxation steps in the region whose queue minimum is smallest before moving on. The key lemma is that, although vertices may be extracted out of global distance order and later corrected, the total number of corrections at each level is bounded by the boundary sizes, giving a geometric sum and total time $O(n)$.

A formal development needs the degree reduction, the recursive division and its linear-time construction, and the potential argument bounding the work at each level.

Key unstated prerequisites needed before this node is ready for formalization:

- Planar graphs and the planar separator theorem, iterated into an $r$-division with $O(n/r)$ regions of size $O(r)$ and $O(\sqrt{r})$ boundary vertices each.
- Construction of a multilevel recursive division in $O(n)$ time.
- Correctness of label-correcting search in which vertices may be extracted out of distance order, provided every vertex is eventually relaxed from its true distance.
- The charging lemma bounding the number of region activations at each level.

## Depends on

- [Planarity by forbidden minors](../../../GraphTheory/graph-coloring/part-01/four-color-theorem/is-planar.md)

## Proof depends on

- [Planarity by forbidden minors](../../../GraphTheory/graph-coloring/part-01/four-color-theorem/is-planar.md)
- [Dijkstra's algorithm with a Fibonacci heap in O(m + n log n) word-RAM time](../shortest-paths/dijkstra-priority-queue-costs/dijkstra-fibonacci-heap-word-ram.md)

## Sources

- M. R. Henzinger, P. Klein, S. Rao and S. Subramanian, "Faster shortest-path algorithms for planar graphs", Journal of Computer and System Sciences 55(1) (1997), 3–23, [https://doi.org/10.1006/jcss.1997.1493](https://doi.org/10.1006/jcss.1997.1493) (main theorem for nonnegative lengths in linear time, stated in Section 1; the recursive division and the charging argument in the subsequent sections).
