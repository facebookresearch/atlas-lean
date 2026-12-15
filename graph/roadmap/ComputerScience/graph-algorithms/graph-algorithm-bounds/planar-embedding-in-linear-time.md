# Planar embeddings in linear time

A *planar drawing* of a graph places its vertices at distinct points of the plane and its edges as curves joining their ends, so that no two edges meet except at a common end. A *planar embedding* records, for each vertex, the clockwise order of its neighbours in some planar drawing. Given a simple [planar graph](../../../GraphTheory/planar-graphs-and-minors/straight-line-planar-drawings/is-planar.md) $G$ with $n$ vertices by its adjacency lists, a planar embedding of $G$ can be computed in $O(n)$ time.

## Depends on

- [Straight-line planar graph](../../../GraphTheory/planar-graphs-and-minors/straight-line-planar-drawings/is-planar.md)

## Expansion

A good expansion adds and links pages for the steps of Boyer and Myrvold's algorithm Planarity: the depth-first search with least-ancestor and lowpoint values (Figure 5, step 1); the Walkup and Walkdown of §§5.1–5.2 and their linear total cost (proof of Theorem 1); the correctness argument of §7; and the recovery of a consistent planar embedding (proof of Corollary 2).

## Sources

- J. M. Boyer and W. J. Myrvold, [“On the Cutting Edge: Simplified O(n) Planarity by Edge Addition”](https://doi.org/10.7155/jgaa.00091), *Journal of Graph Algorithms and Applications* 8(3) (2004), 241–273: §1, p. 242 (planar drawings and planar embeddings); Figure 5, p. 251 (algorithm Planarity, whose input is a simple undirected graph with $n \ge 2$ vertices and at most $3n - 5$ edges); Theorem 1 with its proof, pp. 259–260; Corollary 2 with its proof, p. 260 (a planar embedding of a planar graph in $O(n)$ time); §7, pp. 260–264 (correctness).
