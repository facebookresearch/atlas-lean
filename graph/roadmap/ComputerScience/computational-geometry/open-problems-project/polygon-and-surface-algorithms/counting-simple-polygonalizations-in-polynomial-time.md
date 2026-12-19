# Counting simple polygonalizations in polynomial time

**Question (TOPP 16).** Is there an algorithm that, given a finite set $P$ of $n$ points in the plane, computes the exact number $k(P)$ of [simple polygonalizations](simple-polygonalizations-of-a-planar-point-set.md) of $P$, counted as polygon boundaries, in time polynomial in $n$?

The question asks for the exact count. Generating a simple polygonalization of $P$ uniformly at random, each with probability $1/k(P)$, is a different task and is not part of the question.

## Depends on

- [Simple polygonalizations of a planar point set](simple-polygonalizations-of-a-planar-point-set.md)

## Proof depends on

The question does not assume an answer.

## Remarks

The source's claims beyond the statement above. The problem as posed asks: "Can the number of simple polygonalizations of a set of $n$ points in the plane be computed in polynomial time?" (Statement). On partial results, the source says: "Since simple polygonalizations are exactly non-crossing Hamilton cycles, this framework yields an $n^{O(\sqrt n)}$ algorithm for counting them", referring to Marx and Miltzow's framework, and "Certain special cases are known (e.g., for computing the number of monotone simple polygonalizations), but the general problem remains open." On sampling: "The problem is closely related to that of generating a 'random' instance of a simple polygon on a given set of vertices, with each instance being generated with probability $1/k$, where $k$ is the total number of simple polygonalizations. Heuristic methods are known and implemented" (Partial and Related Results). Marx and Miltzow write: "We present an algorithm that computes the number of triangulations on a given set of $n$ points in time $n^{(11+ o(1))\sqrt{n}}$" and "Based on the above algorithm, we develop a simple and formal framework to count other non-crossing straight-line graphs in $n^{O(\sqrt{n})}$ time. We demonstrate the usefulness of the framework by applying it to counting non-crossing Hamilton cycles, spanning trees, perfect matchings, …" (Abstract).

## Sources

- [The Open Problems Project, problem 16](https://topp.openproblem.net/p16), source file `Problems/P.000016` at revision [e82a6ed](https://github.com/edemaine/topp/tree/e82a6ed90c6e5ee6f6b8b3ad16b356f570864d4d/Problems): Statement, Status/Conjectures ("Open"), and Partial and Related Results.
- D. Marx and T. Miltzow, "Peeling and nibbling the cactus: subexponential-time algorithms for counting triangulations and related problems", *32nd International Symposium on Computational Geometry* (SoCG 2016), LIPIcs 51, 52:1–52:16; arXiv:1603.07340v1, <https://arxiv.org/abs/1603.07340v1>: Abstract.
