# Approximating a minimum-facet separator of two nested nonconvex polyhedra

**Question (TOPP 25).** Is there a polynomial-time algorithm that, given polyhedra $Q$ and $P$ in $\mathbb{R}^3$ with $Q$ nested inside
$P$, neither of them necessarily convex, with a total of $n$ facets, computes a separator of $P$ and $Q$ that is an
$O(\log n)$-approximation of a [minimum-facet separator](minimum-facet-separator-of-two-nested-polyhedra.md)? This is the
question for general surfaces in the separation model: a surface approximated within a tolerance is represented by two
nested polyhedra that sandwich it, and the approximation factor bounds only the number of facets. The sources name no
factor; this page asks for $O(\log n)$, the factor Mitchell and Suri achieve when one of the polyhedra is convex
(Theorem 3.1) and one of the factors TOPP lists for the known cases.

## Depends on

- [Minimum-facet separator of two nested polyhedra](minimum-facet-separator-of-two-nested-polyhedra.md)
- [Approximation algorithms and approximation ratios](../../../approximation-algorithms/approximation-algorithms-and-approximation-ratios.md)

## Proof depends on

The question does not assume an answer.

## Remarks

The source's claims beyond the statement above. The problem as posed reads: "How efficiently can one compute a polyhedral
surface that is an $\epsilon$-approximation of a given triangulated surface in $\mathbb{R}^3$?" (Statement), with status "Open".
Its partial results state that "It is NP-hard to obtain the minimum-facet surface separating two nested convex polytopes …,
if they are allowed to have distinct structures; the complexity is open when one polytope is an offset of the other (e.g.,
if they arise as offsets of an underlying convex polytope that we seek to approximate)", that "Polynomial-time approximation algorithms are known … for the case of nested convex polyhedra, and for separating two
terrain surfaces, achieving factors within $O(1)$ or $O(\log n)$ of optimal", and that "no polynomial-time approximation
results are known for general surfaces". Mitchell and Suri describe the separation model: "By 'fattening' a surface … by an
amount $\varepsilon$, one obtains a pair of new surfaces $P$ and $Q$ that 'sandwich' [it] between them. A minimum polyhedral
separator of $P$ and $Q$ is a surface of least combinatorial complexity that approximates [it] within a tolerance of
$\varepsilon$" (Sec. 1.1, p. 97). Their Theorem 3.1 states: "Let $P$ and $Q$ be two polyhedra in three dimensions, one of which
is convex, with a total of $n$ facets. One can find an $O(\log n)$-approximation of a minimum-facet polyhedral separator of
$P$ and $Q$ in $O(n^4)$ time" (p. 110), and they write that "The problem of finding approximation algorithms for separation
of a family of non-convex polyhedra in three (or more) dimensions remains open" (Sec. 7, problem (3), p. 113).

## Sources

- [The Open Problems Project, problem 25](https://topp.openproblem.net/p25), source file `Problems/P.000025` at revision [e82a6ed](https://github.com/edemaine/topp/tree/e82a6ed90c6e5ee6f6b8b3ad16b356f570864d4d/Problems): Statement, Status/Conjectures ("Open") and Partial and Related Results.
- J. S. B. Mitchell and S. Suri, "Separation and approximation of polyhedral objects", *Comput. Geom.* 5 (1995), 95–114, <https://doi.org/10.1016/0925-7721(95)00006-U>, read in the copy <https://sites.cs.ucsb.edu/~suri/cs235/Rlist/MitchellSuri.pdf>: Sec. 1.1, p. 97; Theorem 3.1, p. 110; Sec. 7, p. 113.
