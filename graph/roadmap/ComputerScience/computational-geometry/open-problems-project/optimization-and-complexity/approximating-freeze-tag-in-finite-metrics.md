# Approximating freeze-tag in finite metrics

For the [freeze-tag problem](the-freeze-tag-problem.md) with $n$ robots in an arbitrary finite metric space, is there a polynomial-time algorithm whose wake-up tree has makespan at most $\rho(n)$ times the least makespan, for an approximation ratio $\rho(n)$ that grows asymptotically more slowly than $\log n$, that is, $\rho(n) = o(\log n)$?

**Status (2026-12-12).** Answered affirmatively: Könemann, Levin and Sinha give a polynomial-time $O(\sqrt{\log n})$-approximation algorithm for the freeze-tag problem in general metrics (*Algorithmica* 41 (2005)), as Arkin, Bender, Fekete, Mitchell and Skutella (Section 1) and Bonichon, Casteigts, Gavoille and Hanusse (DISC 2024, Section 1) record.

The question concerns approximation of the makespan in an arbitrary finite metric. The exact optimum in the plane is [a separate question](complexity-of-planar-freeze-tag.md).

## Depends on

- [The freeze-tag problem](the-freeze-tag-problem.md)
- [Approximation algorithms and approximation ratios](../../../approximation-algorithms/approximation-algorithms-and-approximation-ratios.md)

## Proof depends on

The question does not assume an answer.

## Remarks

The source's claims beyond the statement above. The problem as posed asks: "In more general metric spaces, can one obtain an approximation algorithm with better than $O(\log n)$ performance ratio?" (TOPP, Statement), and records that for general metric spaces the originators "give an $O(\log n)$-approximation algorithm" (TOPP, Partial and Related Results). Arkin, Bender, Fekete, Mitchell and Skutella write that "it is highly nontrivial to obtain an o(log n) approximation bound for general metric spaces, or even on special graphs such as trees", and "More recently, Könemann, Levin, and Sinha [28] gave an O(√log n)-approximation algorithm for the general FTP, in the context of the bounded-degree minimum diameter spanning tree problem. Thus, the authors answer in the affirmative an important open question from [5, 32, 35]." (Section 1); their Table 1 (Section 1.1) lists, for weighted general graphs, the approximation factor "O(√log n) [28]", citing Könemann, Levin and Sinha. In a refereed account, Bonichon, Casteigts, Gavoille and Hanusse write: "For general metrics, the best approximation ratio is O(√log n) [18]." (DISC 2024, Section 1), their reference [18] being J. Könemann, A. Levin and A. Sinha, "Approximating the degree-bounded minimum diameter spanning tree problem", *Algorithmica* 41 (2005), 117–129.

## Sources

- [The Open Problems Project, problem 35](https://topp.openproblem.net/p35), source file `Problems/P.000035` at revision [e82a6ed](https://github.com/edemaine/topp/tree/e82a6ed90c6e5ee6f6b8b3ad16b356f570864d4d/Problems): Statement and Partial and Related Results.
- E. M. Arkin, M. A. Bender, S. P. Fekete, J. S. B. Mitchell and M. Skutella, "The freeze-tag problem: how to wake up a swarm of robots", *Algorithmica* 46 (2006), 193–221, doi:[10.1007/s00453-006-1206-1](https://doi.org/10.1007/s00453-006-1206-1); author copy arXiv:cs/0402045v2: Section 1 and Table 1.
- J. Könemann, A. Levin and A. Sinha, "Approximating the degree-bounded minimum diameter spanning tree problem", *Algorithmica* 41 (2005), 117–129, doi:[10.1007/s00453-004-1121-2](https://doi.org/10.1007/s00453-004-1121-2).
- N. Bonichon, A. Casteigts, C. Gavoille and N. Hanusse, "Freeze-Tag in $L_1$ Has Wake-Up Time Five with Linear Complexity", *38th International Symposium on Distributed Computing* (DISC 2024), LIPIcs, Article 9, doi:[10.4230/LIPIcs.DISC.2024.9](https://doi.org/10.4230/LIPIcs.DISC.2024.9), Section 1, and its reference [18].
