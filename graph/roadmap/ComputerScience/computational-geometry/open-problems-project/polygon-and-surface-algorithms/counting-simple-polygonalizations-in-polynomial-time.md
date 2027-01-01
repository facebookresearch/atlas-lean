# Counting simple polygonalizations in polynomial time

**Question (TOPP 16).** Is there an algorithm that, given a finite set $P$ of $n \ge 3$ points in the plane, computes the exact number $k(P)$ of [simple polygonalizations](simple-polygonalizations-of-a-planar-point-set.md) of $P$, counted as polygon boundaries, in time polynomial in $n$?

The question asks for the exact count. Generating a simple polygonalization of $P$ uniformly at random, each with probability $1/k(P)$ when $k(P) > 0$, is a different task and is not part of the question.

## Depends on

- [Simple polygonalizations of a planar point set](simple-polygonalizations-of-a-planar-point-set.md)

## Proof depends on

The question does not assume an answer.

## Remarks

TOPP 16 asks for the exact number in polynomial time, and lists the question as open (Statement and Status/Conjectures). The simple polygonalizations of a point set, taken as edge sets, are its noncrossing Hamiltonian cycles, so the framework of Marx and Miltzow, developed for counting triangulations and other noncrossing straight-line graphs, counts them in subexponential time $n^{O(\sqrt n)}$ (Marx and Miltzow, Abstract; TOPP 16, Partial and Related Results). TOPP 16 also mentions special cases that are solved, such as monotone polygonalizations, and heuristic methods for generating random polygons on a given vertex set (Partial and Related Results).

## Sources

- [The Open Problems Project, problem 16](https://topp.openproblem.net/p16), source file `Problems/P.000016` at revision [e82a6ed](https://github.com/edemaine/topp/tree/e82a6ed90c6e5ee6f6b8b3ad16b356f570864d4d/Problems): Statement, Status/Conjectures, and Partial and Related Results.
- D. Marx and T. Miltzow, "Peeling and nibbling the cactus: subexponential-time algorithms for counting triangulations and related problems", *32nd International Symposium on Computational Geometry* (SoCG 2016), LIPIcs 51, 52:1–52:16; arXiv:1603.07340v1, <https://arxiv.org/abs/1603.07340v1>: Abstract.
