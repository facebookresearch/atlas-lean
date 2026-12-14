# Dynamic cell-probe lower bounds above log squared for explicit problems

Does there exist an explicit dynamic data structure problem for which every cell-probe structure with word size $\Theta(\log n)$ has $\max\{t_u, t_q\} = \omega(\log^2 n)$, where $t_u$ and $t_q$ are the amortized update and query costs over $n$ operations? The strongest bound in the cited sources is $\Omega((\log n/\log\log n)^2)$.

**Model.** A dynamic data structure problem specifies an initial state, a set of updates and a set of queries with answers determined by the sequence of updates so far. A dynamic cell-probe structure with $w$-bit cells has amortized update cost $t_u$ and amortized query cost $t_q$ if every sequence of $m_u$ updates and $m_q$ queries is served with at most $m_ut_u + m_qt_q$ cell probes in total, computation being free ([Amortized update and query cost of a dynamic cell-probe structure](../amortized-persistent-and-concurrent-structures/dynamic-information-transfer-lower-bounds/amortized-cell-probe-costs.md)). Randomized structures bound the expected number of probes and must answer each query correctly with probability at least $2/3$. A family of problems is explicit if updates and queries have $O(\log n)$-bit descriptions and answers are computable in time polynomial in $n$ from the update sequence.

**Question.** Is there an explicit dynamic problem such that every randomized cell-probe structure for it with word size $w = \Theta(\log n)$, run on sequences of $n$ operations, has $\max\{t_u, t_q\} = \omega(\log^2 n)$?

## Depends on

- [Amortized update and query cost of a dynamic cell-probe structure](../amortized-persistent-and-concurrent-structures/dynamic-information-transfer-lower-bounds/amortized-cell-probe-costs.md)

## Proof depends on

None.

## What would settle it

- A positive answer: an explicit problem with a proved lower bound $\max\{t_u, t_q\} = \omega(\log^2 n)$ for $w = \Theta(\log n)$, which would require going beyond the chronogram and cell-sampling techniques as currently combined.
- A negative answer: a proof that every explicit dynamic problem admits structures with $\max\{t_u, t_q\} = O(\log^2 n)$, which would also imply strong upper bounds far beyond current algorithms.

## Status

As of 2026-12-12, the cited sources pose this as an open question in the versions cited; this page does not certify its present status. Fredman and Saks introduced the chronogram method, which gives bounds of order $\log n/\log\log n$. Pătraşcu and Demaine prove $\Omega(\log n)$ for dynamic connectivity and partial sums ([Patrascu-Demaine logarithmic cell-probe lower bound for dynamic connectivity](../disjoint-sets-and-dynamic-trees/fully-dynamic-connectivity-and-spanning-forests/patrascu-demaine-connectivity-lower-bound.md)). Larsen proves $t_q = \Omega((\log n/\log(wt_u))^2)$ for weighted orthogonal range counting, hence $\Omega((\log n/\log\log n)^2)$ for $w = \Theta(\log n)$ and polylogarithmic $t_u$ ([Larsen's lower bound for dynamic range counting](../cell-sampling-and-range-counting-lower-bounds/dynamic-range-counting-lower-bound.md)). For Boolean problems, Larsen, Weinstein and Yu prove the first super-logarithmic bound, $\widetilde{\Omega}(\log^{1.5} n)$. No bound of the form $\omega(\log^2 n)$ is known for any explicit problem in these sources.

## Sources

- M. L. Fredman and M. E. Saks, "The cell probe complexity of dynamic data structures", Proceedings of the 21st ACM Symposium on Theory of Computing (1989).
- M. Pătraşcu and E. D. Demaine, "Logarithmic lower bounds in the cell-probe model", SIAM Journal on Computing 35(4) (2006) 932–963, [doi:10.1137/S0097539705447256](https://doi.org/10.1137/S0097539705447256).
- K. G. Larsen, "The cell probe complexity of dynamic range counting", Proceedings of the 44th ACM Symposium on Theory of Computing (2012); [arXiv:1105.5933v2](https://arxiv.org/abs/1105.5933v2).
- K. G. Larsen, O. Weinstein and H. Yu, "Crossing the logarithmic barrier for dynamic Boolean data structure lower bounds", Proceedings of the 50th ACM Symposium on Theory of Computing (2018); [arXiv:1703.03575v1](https://arxiv.org/abs/1703.03575v1).
