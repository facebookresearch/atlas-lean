# Subquadratic minimum-link paths in a polygonal domain

**Question (TOPP 22).** Is there an algorithm that, given a [polygonal domain](minimum-link-paths-in-a-polygonal-domain.md) $D$ of size $n$ and two points $s, t \in D$, computes a [minimum-link $s$–$t$ path](minimum-link-paths-in-a-polygonal-domain.md) in $D$ in $o(n^2)$ time?

## Depends on

- [Minimum-link paths in a polygonal domain](minimum-link-paths-in-a-polygonal-domain.md)

## Proof depends on

The question does not assume an answer.

## Remarks

The source's claims beyond the statement above. The problem as posed asks: "Can a minimum-link path among polygonal obstacles be found in subquadratic time?" (Statement); "The best algorithm known requires essentially quadratic time in the worst case" (Partial and Related Results); and the related question asks: "What is the complexity of computing minimum-link paths in three dimensions?" (Related Open Problems). Mitchell, Polishchuk and Sysikaski write that "The algorithm of Mitchell, Rote and Woeginger computes a minimum-link path in $O(n^2 \alpha^2(n) \log n)$ time, where $\alpha$ is the inverse Ackermann function" (§1), and prove: "Determining the link distance, for paths with unrestricted orientations, between two points of a polygonal domain with holes is 3SUM-hard. In particular, it is 3SUM-hard to decide if there exists a 3-link path between two points in a rectilinear domain" (Theorem 2.1). Kostitsyna, Löffler, Polishchuk and Staals write, of the three-dimensional question: "Our results imply that the problem is NP-hard even on terrains (and hence, due to discreteness of the answer, there is no FPTAS unless P=NP), but admits a PTAS" (Abstract).

## Sources

- [The Open Problems Project, problem 22](https://topp.openproblem.net/p22), source file `Problems/P.000022` at revision [e82a6ed](https://github.com/edemaine/topp/tree/e82a6ed90c6e5ee6f6b8b3ad16b356f570864d4d/Problems): Statement, Status/Conjectures ("Open"), Partial and Related Results, and Related Open Problems.
- J. S. B. Mitchell, V. Polishchuk and M. Sysikaski, "Minimum-link paths revisited", *Computational Geometry: Theory and Applications* 47(6) (2014), doi:[10.1016/j.comgeo.2013.12.005](https://doi.org/10.1016/j.comgeo.2013.12.005); arXiv:1302.3091v1, <https://arxiv.org/abs/1302.3091v1>: §1 and Theorem 2.1.
- I. Kostitsyna, M. Löffler, V. Polishchuk and F. Staals, "On the complexity of minimum-link path problems", *32nd International Symposium on Computational Geometry* (SoCG 2016), LIPIcs 51, doi:[10.4230/LIPIcs.SoCG.2016.49](https://doi.org/10.4230/LIPIcs.SoCG.2016.49); full version arXiv:1603.06972v1, <https://arxiv.org/abs/1603.06972v1>: Abstract.
