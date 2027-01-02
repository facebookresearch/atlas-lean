# Hopcroft–Tarjan linear-time planarity testing theorem

Deciding whether an undirected simple graph is planar can be performed deterministically in linear time in the number of vertices.

**Theorem (Hopcroft and Tarjan, 1974).** Given an undirected simple graph $G = (V, E)$ with $n = |V|$ vertices and $m = |E|$ edges in adjacency-list representation, there is a deterministic RAM algorithm that decides whether $G$ admits a topological (combinatorial) planar embedding in worst-case time $O(n)$ (rejecting immediately whenever $m > 3n - 6$ for $n \ge 3$; equivalence with straight-line planarity is Fáry's theorem).

## Depends on

- [Straight-line planar graph](../../../GraphTheory/planar-graphs-and-minors/straight-line-planar-drawings/is-planar.md)

## Proof depends on

- [Articulation points, bridges and biconnected components in linear time](../graph-algorithm-bounds/articulation-points-and-bridges/reporting-cuts-and-components-in-linear-time.md)
- [Edge and face bounds for planar graphs](../../../GraphTheory/planar-graphs-and-minors/edge-and-face-bounds-for-planar-graphs.md)

## Expansion

Add a planned prerequisite page for Fáry's theorem equating combinatorial/topological planarity with straight-line planarity ([Straight-line planar graph](../../../GraphTheory/planar-graphs-and-minors/straight-line-planar-drawings/is-planar.md)). Formalize biconnected components (blocks, [Articulation points, bridges and biconnected components in linear time](../graph-algorithm-bounds/articulation-points-and-bridges/reporting-cuts-and-components-in-linear-time.md)), depth-first palm trees with lowpoint values $\mathrm{lowpt}_1, \mathrm{lowpt}_2$, and path-addition (ear) decompositions of biconnected graphs. Prove: (1) planarity reduces in $O(n)$ time to planarity of biconnected components with at most $3n - 6$ edges ([Edge and face bounds for planar graphs](../../../GraphTheory/planar-graphs-and-minors/edge-and-face-bounds-for-planar-graphs.md)); (2) ordering adjacency lists by lowpoint via bucket sort and decomposing the graph into paths along the DFS tree produces a nested conflict graph of attachments; and (3) maintaining left/right embedding stacks in $O(n)$ amortized time checks bipartiteness of the interlacement graph to decide planarity. (Constructing an explicit combinatorial embedding in $O(n)$ time via the Mehlhorn–Mutzel 1996 embedding phase belongs on a companion page.)

## Sources

- J. E. Hopcroft and R. E. Tarjan, "Efficient planarity testing", *Journal of the ACM* 21(4) (1974), 549–568.
