# Exact minimum-length perfect matching of planar points

What is the time complexity of computing, for a set of $2n$ points in $\mathbb{R}^2$, a [minimum-length perfect matching](minimum-length-euclidean-perfect-matching.md), one whose total Euclidean edge length is exactly the least possible, as a function of $n$?

An approximation algorithm, which returns a matching whose cost is within a factor $1 + \varepsilon$ of the minimum, does not answer the question. The bipartite version is [asked separately](exact-minimum-length-bipartite-matching-of-planar-points.md).

## Depends on

- [Minimum-length Euclidean perfect matching of planar points](minimum-length-euclidean-perfect-matching.md)

## Proof depends on

The question does not assume an answer.

## Remarks

The source's claims beyond the statement above. The problem as posed asks: "What is the complexity of computing a minimum-cost Euclidean matching for $2n$ points in the plane? The cost of a matching is the total length of the edges in the matching." (Statement), and it is "Open." (Status/Conjectures). "An algorithm that achieves the minimum and runs in nearly $O(n^{2.5})$ time has long been available. This was improved to $O(n^{1.5} \log^5 n)$" (Partial and Related Results, citations omitted). For approximations, "Recently Arora showed how to achieve a $(1+\epsilon)$-approximation in $n (\log n)^{O(1/\epsilon)}$ time, and this has been improved to $O((n/\epsilon^3) \log^6 n)$ time" (Partial and Related Results, citations omitted).

## Sources

- [The Open Problems Project, problem 6](https://topp.openproblem.net/p6), source file `Problems/P.000006` at revision [e82a6ed](https://github.com/edemaine/topp/tree/e82a6ed90c6e5ee6f6b8b3ad16b356f570864d4d/Problems): Statement, Status/Conjectures, and Partial and Related Results.
