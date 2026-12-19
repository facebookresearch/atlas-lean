# Logarithmic dynamic planar nearest-neighbor queries

Is there a [dynamic planar nearest-neighbor](dynamic-planar-nearest-neighbor-queries.md) data structure in which, with $n$ the current number of sites,

- each insertion and each deletion takes $O(\log n)$ [amortized](../../../data-structures/amortized-analysis/amortized-cost.md) time, expected amortized time if the structure is randomized, and
- each nearest-neighbor query takes $O(\log n)$ worst-case time?

The source asks only for "$O(\log n)$ time"; this page measures the time of updates and of queries as the partial results the source lists do. The same question with $O(\log n)$ worst-case bounds for insertions and deletions, or for a deterministic structure, is stronger.

## Depends on

- [Dynamic planar nearest-neighbor queries](dynamic-planar-nearest-neighbor-queries.md)
- [Amortized cost of an operation](../../../data-structures/amortized-analysis/amortized-cost.md)

## Proof depends on

The question does not assume an answer.

## Remarks

The source's claims beyond the statement above. The problem as posed asks: "Is there a data structure maintaining a set of $n$ points in the plane subject to insertions, deletions, and nearest-neighbor queries in $O(\log n)$ time?", and adds: "This problem reduces to maintaining the convex hull of a set of $n$ points in 3D subject to insertions, deletions, and extreme-point queries" (Statement). Agarwal and Matoušek's paper "describes two data structures: one supports updates in $O(n^\epsilon)$ amortized time and queries in $O(\log n)$ worst-case time, while the other supports updates in $O(\log^2 n)$ amortized time queries in $O(n^\epsilon)$ worst-case time, for any $\epsilon > 0$"; Chan's "data structure supports insertions in $O(\log^3 n)$ expected amortized time, deletions in $O(\log^6 n)$ expected amortized time, and extreme-point or nearest-neighbor queries in $O(\log^2 n)$ worst-case time" (Partial and Related Results).

## Sources

- [The Open Problems Project, problem 63](https://topp.openproblem.net/p63), source file `Problems/P.000063` at revision [e82a6ed](https://github.com/edemaine/topp/tree/e82a6ed90c6e5ee6f6b8b3ad16b356f570864d4d/Problems): Statement, Status/Conjectures ("Open") and Partial and Related Results.
- P. K. Agarwal and J. Matoušek, "Dynamic half-space range reporting and its applications", *Algorithmica* 13 (1995), 325–345, cited by the source as its FOCS 1992 version.
- T. M. Chan, "A dynamic data structure for 3-d convex hulls and 2-d nearest neighbor queries", *Proceedings of the 17th Annual ACM-SIAM Symposium on Discrete Algorithms* (SODA 2006), 1196–1202; *Journal of the ACM* 57(3) (2010), article 16.
