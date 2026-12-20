# Exact minimum-length bipartite matching of planar points

What is the time complexity of computing, for $n$ red and $n$ blue points in $\mathbb{R}^2$, a [minimum-length bipartite matching](minimum-length-euclidean-bipartite-matching.md), one whose total Euclidean edge length is exactly the least possible among perfect matchings that join points of different colors, as a function of $n$?

An approximation algorithm, which returns a matching whose cost is within a factor $1 + \varepsilon$ of the minimum, does not answer the question. The monochromatic version is [asked separately](exact-minimum-length-perfect-matching-of-planar-points.md). The source fixes no model of computation.

## Depends on

- [Minimum-length Euclidean bipartite matching of planar points](minimum-length-euclidean-bipartite-matching.md)

## Proof depends on

The question does not assume an answer.

## Related topics

- [Separating two sums of square roots](../optimization-and-complexity/separating-two-sums-of-square-roots.md) (TOPP 33)

## Remarks

The source's claims beyond the statement above, as of the TOPP entry's last revision, 13 December 2001. The problem as posed asks: "What is the complexity of computing a minimum-cost Euclidean matching for $2n$ points in the plane? The cost of a matching is the total length of the edges in the matching." (Statement), and it is "Open." (Status/Conjectures). For "bipartite matching, in which the points are red or blue and the matching connects points of different color", "$O(n^{2+\epsilon})$ has been achieved, and a $(1+\epsilon)$-approximation can be found in $O((n/\epsilon)^{1.5} \log^5 n)$ time" (Partial and Related Results, citations omitted).

## Sources

- [The Open Problems Project, problem 6](https://topp.openproblem.net/p6), source file `Problems/P.000006` at revision [e82a6ed](https://github.com/edemaine/topp/tree/e82a6ed90c6e5ee6f6b8b3ad16b356f570864d4d/Problems), entry last revised 13 December 2001: Statement, Status/Conjectures, and Partial and Related Results; its citations there are P. K. Agarwal, A. Efrat and M. Sharir, "Vertical decomposition of shallow levels in 3-dimensional arrangements and its applications", *SIAM J. Comput.* 29 (2000), for $O(n^{2+\epsilon})$, and K. R. Varadarajan and P. K. Agarwal, "Approximation algorithms for bipartite and non-bipartite matching in the plane", *SODA* 1999, for the approximation.
