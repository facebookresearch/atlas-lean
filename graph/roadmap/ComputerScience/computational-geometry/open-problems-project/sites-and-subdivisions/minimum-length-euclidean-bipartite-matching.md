# Minimum-length Euclidean bipartite matching of planar points

Let $R$ and $B$ be disjoint sets of $n$ red and $n$ blue points in $\mathbb{R}^2$. A *bipartite perfect matching* of $R$ and $B$ is a [perfect matching](../../../../GraphTheory/matchings-and-flows/stable-marriage-problem/perfect-matching.md) between $R$ and $B$, a bijection $\sigma \colon R \to B$; its *edges* are the pairs $\{r, \sigma(r)\}$ for $r \in R$, each joining a red point to a blue point. Its *cost* is $c(\sigma) = \sum_{r \in R} \lVert r - \sigma(r) \rVert$, the total Euclidean length of its edges. A *minimum-length bipartite matching* is a bipartite perfect matching of least cost; one exists because there are $n!$ bipartite perfect matchings.

Without the color restriction this is [the monochromatic model](minimum-length-euclidean-perfect-matching.md).

## Depends on

- [Perfect matching](../../../../GraphTheory/matchings-and-flows/stable-marriage-problem/perfect-matching.md)

## Related topics

- [Matching in a bipartite graph](../../../graph-algorithms/spanning-trees-flows-matchings/maximum-bipartite-matching/is-matching.md): matchings in a finite bipartite graph, with no geometry.

## Sources

- S. Bandyapadhyay, A. Maheshwari and M. Smid, "Exact and Approximation Algorithms for Many-To-Many Point Matching in the Plane", *32nd International Symposium on Algorithms and Computation* (ISAAC 2021), LIPIcs 212, Article 44, doi:[10.4230/LIPIcs.ISAAC.2021.44](https://doi.org/10.4230/LIPIcs.ISAAC.2021.44), Section 2: "In the bipartite perfect matching problem, we are given an edge-weighted bipartite graph $G = (R, B, E)$ containing a perfect matching, and the goal is to find a perfect matching having the minimum cost or sum of the edge-weights." and "$R$ and $B$ might be two sets of points in the plane, and $G$ is the complete bipartite graph induced by the bipartition $(R, B)$"; Section 1, the cost of a pair of points as "the (Euclidean) distance $d(p, q)$ between $p$ and $q$".
- [The Open Problems Project, problem 6](https://topp.openproblem.net/p6), source file `Problems/P.000006` at revision [e82a6ed](https://github.com/edemaine/topp/tree/e82a6ed90c6e5ee6f6b8b3ad16b356f570864d4d/Problems): entry last revised 13 December 2001: Statement (the cost of a matching as the total length of its edges) and Partial and Related Results ("bipartite matching, in which the points are red or blue and the matching connects points of different color").
