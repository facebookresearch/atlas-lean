# Hopcroft–Tarjan linear-time planarity testing theorem

Deciding whether an undirected simple graph is planar can be performed deterministically in linear time in the number of vertices.

**Theorem (Hopcroft and Tarjan, 1974).** Given an undirected simple graph $G = (V, E)$ with $n = |V|$ vertices and $m = |E|$ edges in adjacency-list representation, there is a deterministic RAM algorithm that decides whether $G$ is planar in worst-case time $O(n)$ (rejecting immediately whenever $m > 3n - 6$ for $n \ge 3$).

Moreover, Mehlhorn and Mutzel (1996) extended the Hopcroft–Tarjan path-addition algorithm to construct an explicit combinatorial planar embedding in $O(n)$ time whenever $G$ is planar.

## Depends on

- [Straight-line planar graph](../../../GraphTheory/planar-graphs-and-minors/straight-line-planar-drawings/is-planar.md)

## Proof depends on

- [Articulation points and bridges via depth-first search](../graph-algorithm-bounds/articulation-points-and-bridges-via-depth-first.md)
- [Edge and face bounds for planar graphs](../../../GraphTheory/planar-graphs-and-minors/edge-and-face-bounds-for-planar-graphs.md)

## Expansion

Formalize biconnected components (blocks), depth-first palm trees with lowpoint values $\mathrm{lowpt}_1, \mathrm{lowpt}_2$, and path-addition (ear) decompositions of biconnected graphs. Prove: (1) planarity reduces in $O(n)$ time to planarity of biconnected components with at most $3n - 6$ edges; (2) ordering adjacency lists by lowpoint via bucket sort and decomposing the graph into paths along the DFS tree produces a nested conflict graph of attachments; and (3) maintaining left/right embedding stacks in $O(n)$ amortized time checks bipartiteness of the interlacement graph and constructs a valid rotation system whenever $G$ is planar.

## Sources

- J. E. Hopcroft and R. E. Tarjan, "Efficient planarity testing", *Journal of the ACM* 21(4) (1974), 549–568.
- K. Mehlhorn and P. Mutzel, "On the embedding phase of the Hopcroft and Tarjan planarity testing algorithm", *Algorithmica* 16(2) (1996), 233–242.
