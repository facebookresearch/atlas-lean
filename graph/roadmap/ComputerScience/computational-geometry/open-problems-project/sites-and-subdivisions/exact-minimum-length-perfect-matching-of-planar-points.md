# Exact minimum-length perfect matching of planar points

What is the time complexity of computing, for a set of $2n$ points in $\mathbb{R}^2$, a [minimum-length perfect matching](minimum-length-euclidean-perfect-matching.md), one whose total Euclidean edge length is exactly the least possible, as a function of $n$?

An approximation algorithm, which returns a matching whose cost is within a factor $1 + \varepsilon$ of the minimum, does not answer the question. The bipartite version is [asked separately](exact-minimum-length-bipartite-matching-of-planar-points.md). The source fixes no model of computation.

## Depends on

- [Minimum-length Euclidean perfect matching of planar points](minimum-length-euclidean-perfect-matching.md)

## Proof depends on

The question does not assume an answer.

## Related topics

- [Separating two sums of square roots](../optimization-and-complexity/separating-two-sums-of-square-roots.md) (TOPP 33)

## Remarks

The source's claims beyond the statement above, as of the TOPP entry's last revision, 13 December 2001. The entry asks about the complexity of finding, on $2n$ points of the plane, a Euclidean matching of least total edge length (Statement) and lists this exact question as open (Status/Conjectures). It records an exact algorithm, known for a long time by then, with running time nearly $O(n^{2.5})$, and its improvement to $O(n^{1.5} \log^5 n)$ (Partial and Related Results). A later account, by de Berg, Schmidt-Kraepelin and Ştef (ESA 2026, Section 1), credits Varadarajan (its reference [17]) with solving the problem for points of $\mathbb{R}^2$ in $O(n\sqrt n\log^5 n)$ time, as an improvement on Vaidya's work (its reference [16]). For approximations, the TOPP entry records Arora's then recent $(1+\epsilon)$-approximation, with running time $n (\log n)^{O(1/\epsilon)}$, and its improvement to $O((n/\epsilon^3) \log^6 n)$ (Partial and Related Results).

## Sources

- [The Open Problems Project, problem 6](https://topp.openproblem.net/p6), source file `Problems/P.000006` at revision [e82a6ed](https://github.com/edemaine/topp/tree/e82a6ed90c6e5ee6f6b8b3ad16b356f570864d4d/Problems), entry last revised 13 December 2001: Statement, Status/Conjectures, and Partial and Related Results; its citations there are P. M. Vaidya, "Geometry helps in matching", *SIAM J. Comput.* 18 (1989), for nearly $O(n^{2.5})$; K. R. Varadarajan, "A divide-and-conquer algorithm for min-cost perfect matching in the plane", *FOCS* 1998, for $O(n^{1.5}\log^5 n)$; S. Arora, "Polynomial time approximation schemes for Euclidean traveling salesman and other geometric problems", *J. ACM* 45 (1998); and K. R. Varadarajan and P. K. Agarwal, "Approximation algorithms for bipartite and non-bipartite matching in the plane", *SODA* 1999, for the approximations.
- M. de Berg, U. Schmidt-Kraepelin and A.-O. Ştef, "On the Stability of Minimum-Weight Perfect Matching on the Line", *34th Annual European Symposium on Algorithms* (ESA 2026), LIPIcs, Article 27, doi:[10.4230/LIPIcs.ESA.2026.27](https://doi.org/10.4230/LIPIcs.ESA.2026.27), Section 1 (planar exact matching bound).
