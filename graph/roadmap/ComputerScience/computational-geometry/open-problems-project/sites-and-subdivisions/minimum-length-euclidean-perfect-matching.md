# Minimum-length Euclidean perfect matching of planar points

Let $P$ be a set of $2n$ points in $\mathbb{R}^2$. A *perfect matching* of $P$ is a set of $n$ pairs $\{p, q\}$ of points of $P$ in which every point of $P$ lies in exactly one pair; the pairs are its *edges*. Its *cost* is the total Euclidean length of its edges, $\sum_{\{p,q\}} \lVert p - q \rVert$. A *minimum-length perfect matching* of $P$ is a perfect matching of least cost; one exists because $P$ has finitely many perfect matchings.

The bipartite version, in which every edge joins two points of different colors, is [a separate model](minimum-length-euclidean-bipartite-matching.md).

## Related topics

- [Matching in a bipartite graph](../../../graph-algorithms/spanning-trees-flows-matchings/maximum-bipartite-matching/is-matching.md): matchings in a finite bipartite graph, with no geometry.

## Sources

- [The Open Problems Project, problem 6](https://topp.openproblem.net/p6), source file `Problems/P.000006` at revision [e82a6ed](https://github.com/edemaine/topp/tree/e82a6ed90c6e5ee6f6b8b3ad16b356f570864d4d/Problems): Statement (a minimum-cost Euclidean matching for $2n$ points in the plane, "The cost of a matching is the total length of the edges in the matching.").
