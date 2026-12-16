# Pseudo-regret of modified UCT

Let $D \ge 1$ and $0 < \beta < 1$, let $N = 2^{D+1} - 1$, and run [modified UCT](modified-uct.md) on the binary tree
of depth $D$, with any rule among tied children. Then with probability at least $1 - 2\beta$, for every $n \ge 1$,

$$
\bar R_n \le \frac{1 + \sqrt 2}{2}\big((1 + \sqrt 2)^D - 1\big) \sqrt{n \log\frac{2N\, n(n+1)}{\beta}} + \frac{3^D - 1}{2}.
$$

## Depends on

- [Modified UCT](modified-uct.md)
- [Bandit tree search on a binary tree](bandit-tree-search.md)
- [Real logarithm](../../../../Analysis/special-functions/elementary-transcendental-functions/real-logarithm/log.md)
- [Real square root](../../../../Analysis/special-functions/elementary-transcendental-functions/real-square-root/sqrt.md)

## Proof depends on

- [Conditional Hoeffding lemma](../../../../Probability/concentration-inequalities/azuma-s-inequality/has-cond-subgaussian-mgf-of-mem-icc-of-c.md)
- [Azuma–Hoeffding inequality for conditionally sub-Gaussian increments](../../../../Probability/concentration-inequalities/sub-gaussian-random-variables-and-tail-bounds/measure-sum-ge-le-of-has-cond-subgaussian-mgf.md)
- [Bounded optional stopping, conditional form, supermartingale dual](../../../../Probability/martingales/optional-stopping-theorem/cond-exp-stopped-value-le-stopped-value.md)
- [Countable subadditivity of a measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-i-union-le.md)

## Sources

- P.-A. Coquelin and R. Munos, "Bandit algorithms for tree search", in *Proceedings of the 23rd Conference on Uncertainty in Artificial Intelligence (UAI 2007)*, Vancouver, 2007; the version read is the HAL deposit, cited by the pages of its PDF file, whose first page is HAL's cover, <https://inria.hal.science/inria-00150207v1>: Section 3, Theorem 1 (p. 5), whose proof the source gives in the report, and Proposition 1, Azuma's inequality (p. 4).
- P.-A. Coquelin and R. Munos, *Bandit algorithms for tree search*, INRIA research report RR-6141, 2007, cited by its printed pages, <https://inria.hal.science/inria-00136198v2>, also arXiv:cs/0703062: Section 3, Theorem 1 and its proof (pp. 8–10).
  - **The probability.** Theorem 1 states the bound with probability at least $1 - \beta$. Its proof puts the probability that one of its at most $2N$ events fails for some count below $\sum_n \beta_n$ each, whereas Azuma's inequality, which is two-sided, gives $2\beta_n$ for each count; the proof then covers probability at least $1 - 2\beta$, which the page states.
  - **The version.** The report proves the bound for its version of the algorithm, with $\sqrt{2\log(1/\beta_n)/n}$ in the bounds and the factor $\frac{1+\sqrt 2}{\sqrt 2}\sqrt 2$ in the regret. The page follows the conference version, whose terms come from the same induction when Azuma's inequality is used with the constant of the conference version's Proposition 1.
  - **Proposition 1.** The conference version states Azuma's inequality for increments with $0 \le Y_t \le d_t$, which together with a zero conditional mean forces $Y_t = 0$. The inequality holds, and the proofs use it, for increments that lie in an interval of length $d_t$ fixed by the past, here $d_t = 1$.
  - **Ties.** The proof uses only that the chosen child has a largest bound, so the bound holds for every rule among tied children.
