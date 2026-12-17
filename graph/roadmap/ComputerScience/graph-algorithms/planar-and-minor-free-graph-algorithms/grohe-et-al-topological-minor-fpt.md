# Grohe–Kawarabayashi–Marx–Wollan FPT topological subgraph testing

Grohe, Kawarabayashi, Marx and Wollan showed that deciding whether a graph $H$ is a topological minor of a graph $G$ is fixed-parameter tractable in the size of $H$, solvable in time $f(H)\, n^{3}$ for a computable function $f$.

**Theorem (Grohe, Kawarabayashi, Marx and Wollan, 2011).** A graph $H$ is a *topological minor* of a graph $G$ if some subgraph of $G$ is isomorphic to a subdivision of $H$, that is, to a graph obtained from $H$ by replacing edges with internally vertex-disjoint paths. There are a computable function $f$ and an algorithm that, given finite graphs $H$ and $G$, with $n = |V(G)|$, decides whether $H$ is a topological minor of $G$ in time $f(H) \cdot n^{3}$. In particular, topological minor testing is fixed-parameter tractable when parameterized by $|V(H)| + |E(H)|$.

## Expansion

The algorithm generalizes the irrelevant-vertex technique for minors. If $G$ has bounded treewidth, dynamic programming finds a topological model of $H$. Otherwise $G$ contains a large wall. If the wall is flat and far from the high-degree part of $G$, a vertex in its center is irrelevant and can be deleted. The new difficulty is that topological minors require branch vertices of high degree: the paper proves a structure theorem for graphs excluding a topological minor, showing that a graph excluding $H$ topologically either has a small set of vertices separating all high-degree vertices from a large wall, or has a decomposition into pieces that are almost embeddable or have few vertices of large degree. In each case the problem reduces to a bounded number of disjoint-paths-like problems with constraints on degrees, solved with Robertson–Seymour methods.

The formalization rests on the structure theorem for excluded topological minors, the irrelevant vertex argument, and dynamic programming on tree decompositions.

Key unstated prerequisites needed before this node is ready for formalization:

- Subdivisions and topological minors, and the fact that a topological minor is a minor but not conversely.
- The grid theorem and wall-based irrelevant vertex arguments from the Graph Minors series.
- A structure theorem for graphs excluding a fixed topological minor (bounded-degree versus almost-embeddable pieces).
- Algorithms for the $k$ disjoint paths problem used as subroutines.

## Depends on

- [Graph minor relation](../../../GraphTheory/planar-graphs-and-minors/graph-minors/is-minor.md)

## Proof depends on

- [Graph minor relation](../../../GraphTheory/planar-graphs-and-minors/graph-minors/is-minor.md)
- [Grid theorem (Robertson–Seymour)](../../../GraphTheory/planar-graphs-and-minors/tree-width/exists-grid-minor-of-not-has-treewidth-a.md)
- [Tree-width at most $k$](../../../GraphTheory/planar-graphs-and-minors/tree-width/has-treewidth-at-most.md)

## Sources

- M. Grohe, K. Kawarabayashi, D. Marx and P. Wollan, "Finding topological subgraphs is fixed-parameter tractable", Proceedings of the 43rd Annual ACM Symposium on Theory of Computing (STOC 2011), 479–488, [https://doi.org/10.1145/1993636.1993700](https://doi.org/10.1145/1993636.1993700) (main result, as stated in the abstract).
