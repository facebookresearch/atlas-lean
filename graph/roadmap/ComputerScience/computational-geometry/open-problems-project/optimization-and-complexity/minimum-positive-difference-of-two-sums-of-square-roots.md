# Minimum positive difference of two sums of square roots

For integers $n \ge 1$ and $k \ge 1$, let $r(n, k)$ be the least positive value of

$$
\left| \sum_{i=1}^{k} \sqrt{a_i} - \sum_{i=1}^{k} \sqrt{b_i} \right|
$$

over all integers $a_1, \dots, a_k, b_1, \dots, b_k$ with $0 \le a_i, b_i \le n$, repetitions allowed; choices that make the difference zero are discarded before taking the minimum, which exists because there are finitely many choices. The two parameters are kept apart: $k$ is the number of radicals on each side, and $\lceil \log_2 (n+1) \rceil$ is the bit length of the largest radicand.

**Question.** What are tight upper and lower bounds on $r(n, k)$ as a function of $n$ and $k$? In particular, is $\log (1/r(n, k))$ bounded above by a polynomial in $k$ and $\log n$?

## Depends on

None: the question defines $r(n, k)$ from integers and real square roots.

## Proof depends on

The question does not assume an answer.

## Remarks

The source's claims beyond the statement above. The problem as posed asks to "find tight upper and lower bounds on $r(n,k)$, the minimum positive value of $\left| \sum_{i=1}^k \sqrt{a_i} - \sum_{i=1}^k \sqrt{b_i} \right|$ where $a_i$ and $b_i$ are integers no larger than $n$" (TOPP, Statement), and it is "Open, although some weak bounds are known." (Status/Conjectures). "Of particular importance is whether $\lg 1/r(n,k)$ is bounded above by a polynomial in $k$ and $\lg n$. If this statement is true, then the sign of a sum of square roots of integers can be computed in polynomial time." (Motivation). Known bounds include "$-\lg r(n,k) \leq O(2^{2 k} \lg n)$" and, from Qian and Wang, "an upper bound on $r(n,k)$ of $O(n^{-2k+\frac{3}{2}})$" (Partial and Related Results, citations omitted). In a refereed account, Eisenbrand, Haeberle and Singer write: "The question of whether singly-exponential separation bounds for |E| exist, is a highly visible open problem in computing [20], see also [9, Problem 33]." (SoCG 2024, Section 1); and Cheng, Meng, Sun and Chen, for their variant $R(n, k)$ of $k$ radicals with signs in $\{1, 0, -1\}$ against an integer: "If one can show that $R(n, k) \ge 1/2^{\mathrm{poly}(k \log n)}$, then comparing the sum of $k$ square roots of integers no larger than $n$ can be done in time polynomial in $k$ and $\log n$." (Section 1).

## Sources

- [The Open Problems Project, problem 33](https://topp.openproblem.net/p33), source file `Problems/P.000033` at revision [e82a6ed](https://github.com/edemaine/topp/tree/e82a6ed90c6e5ee6f6b8b3ad16b356f570864d4d/Problems): Statement, Status/Conjectures, Motivation, and Partial and Related Results; its citations there for the exponential bound are C. Burnikel, R. Fleischer, K. Mehlhorn and S. Schirra, "A strong and easily computable separation bound for arithmetic expressions involving radicals", *Algorithmica* 27 (2000) (TOPP's reference `bfms-secsb-00`), and a paper of Mehlhorn and Schirra (`ms-gicsb-00`); for the upper bound on $r(n, k)$, a paper of Qian and Wang (`qw-nubdb-05`).
- F. Eisenbrand, M. Haeberle and N. Singer, "An Improved Bound on Sums of Square Roots via the Subspace Theorem", *40th International Symposium on Computational Geometry* (SoCG 2024), LIPIcs 293, Article 54, doi:[10.4230/LIPIcs.SoCG.2024.54](https://doi.org/10.4230/LIPIcs.SoCG.2024.54), Section 1.
- Q. Cheng, X. Meng, C. Sun and J. Chen, "Bounding the sum of square roots via lattice reduction", *Mathematics of Computation* 79 (2010), 1109–1122, doi:[10.1090/S0025-5718-09-02304-7](https://doi.org/10.1090/S0025-5718-09-02304-7); author copy arXiv:0905.4487v1, Definition 1 and Section 1.
