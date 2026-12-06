# Extending pseudosegments by marking original intersections

[TOPP 34](https://topp.openproblem.net/p34) asks for the worst-case number of intersections that must be made vertices in an arrangement of $n$ finite-length planar arcs, any two of which meet in at most one point. For an arrangement $S$, let $I(S)$ be the set of distinct points lying on at least two original arcs. Choose a subset $M\subseteq I(S)$ and subdivide each incident arc at the marked points. A mark is counted once, even when it subdivides several incident arcs. Minimize $|M|$ subject to the pieces extending to an arrangement of curves that go to infinity at both ends and meet pairwise in at most one point. How large can this minimum be over all such $S$ of size $n$?

## Depends on

The finite-length planar arcs, their original intersections and the required extensions are specified in the question.

## Proof depends on

This is an open question as posed by TOPP; no resolution is asserted here.

## Related result

TOPP's summary attributes an $O(n\log n)$ upper bound to Chan. The cited [subdivision proof](chan-arbitrary-cut-subdivision-bound.md) bounds the number of extendible pieces in an $x$-monotone model in which cut points need not be original intersections. That proof does not establish the bound for the distinct marks counted here.

## Sources

- [The Open Problems Project, problem 34](https://topp.openproblem.net/p34), “Statement” and “Partial and Related Results.”
- Timothy M. Chan, *On Levels in Arrangements of Curves*, Discrete & Computational Geometry 29 (2003), 375–393; [author manuscript](https://tmc.web.engr.illinois.edu/curve.pdf) dated March 20, 2002, §§1–3, especially Theorem 3.3 in §3; preliminary version, FOCS 2000, pp. 219–227.
