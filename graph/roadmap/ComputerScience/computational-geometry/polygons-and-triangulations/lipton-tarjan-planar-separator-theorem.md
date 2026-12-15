# Lipton–Tarjan planar separator theorem

The vertices of every planar graph with $n$ vertices can be partitioned into three sets $A,B,C$ such that no edge joins $A$ to $B$, neither $A$ nor $B$ has more than $2n/3$ vertices, and $C$ has at most $2\sqrt{2n}$ vertices. Given the graph by adjacency lists, such a partition can be found in $O(n)$ time.

## Depends on

- [Straight-line planar graph](../../../GraphTheory/planar-graphs-and-minors/straight-line-planar-drawings/is-planar.md)

## Proof depends on

- [Edge and face bounds for planar graphs](../../../GraphTheory/planar-graphs-and-minors/edge-and-face-bounds-for-planar-graphs.md)
- [Planar embeddings in linear time](../../graph-algorithms/graph-algorithm-bounds/planar-embedding-in-linear-time.md)

## Sources

- R. J. Lipton and R. E. Tarjan, [“A Separator Theorem for Planar Graphs”](https://doi.org/10.1137/0136016), *SIAM Journal on Applied Mathematics* 36(2) (1979), 177–189: abstract; Theorem 4 and Corollary 2, pp. 182–183 (the separator bound); §3, pp. 184–188 (the adjacency-list input and linear-time construction).
