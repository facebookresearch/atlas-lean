# Minimum-length Euclidean bipartite matching of planar points

Let $R$ and $B$ be disjoint sets of $n$ red and $n$ blue points in $\mathbb{R}^2$. A *bipartite perfect matching* of $R$ and $B$ is a set of $n$ pairs $\{r, b\}$ with $r \in R$ and $b \in B$ in which every point of $R \cup B$ lies in exactly one pair; every edge joins points of different colors. Its *cost* is the total Euclidean length of its edges, $\sum_{\{r,b\}} \lVert r - b \rVert$. A *minimum-length bipartite matching* is a bipartite perfect matching of least cost.

Without the color restriction this is [the monochromatic model](minimum-length-euclidean-perfect-matching.md).

## Related topics

- [Matching in a bipartite graph](../../../graph-algorithms/spanning-trees-flows-matchings/maximum-bipartite-matching/is-matching.md): matchings in a finite bipartite graph, with no geometry.

## Sources

- [The Open Problems Project, problem 6](https://topp.openproblem.net/p6), source file `Problems/P.000006` at revision [e82a6ed](https://github.com/edemaine/topp/tree/e82a6ed90c6e5ee6f6b8b3ad16b356f570864d4d/Problems): Statement (the cost of a matching as the total length of its edges) and Partial and Related Results ("bipartite matching, in which the points are red or blue and the matching connects points of different color").
