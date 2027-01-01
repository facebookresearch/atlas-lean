# Bruss: the odds theorem for optimal stopping

Bruss's odds theorem gives the optimal strategy for stopping on the last success in a sequence of independent events observed one by one: sum the odds from the end until the sum reaches one, and stop at the first success from that index on.

**Theorem (Bruss, 2000; lower bound Bruss, 2003).** Let $n \ge 1$ and let $I_1, \dots, I_n$ be independent indicator random variables observed sequentially, with $p_j = \Pr[I_j = 1] \lt 1$, $q_j = 1 - p_j$ and odds $r_j = p_j/q_j$. Let $s$ be the largest index such that $\sum_{j=s}^{n} r_j \ge 1$, and $s = 1$ if no such index exists, and put $R_s = \sum_{j=s}^n r_j$. Among all stopping rules adapted to the observations (a rule that never stops, for instance when no success occurs, loses), the rule that stops at the first index $j \ge s$ with $I_j = 1$ maximizes the probability of stopping on the last index $j$ with $I_j = 1$, and the optimal probability is

$$
V_n = \Bigl(\prod_{j=s}^{n} q_j\Bigr)\, R_s \ \ge\ R_s\, e^{-R_s}.
$$

If $\sum_{j=1}^{n} r_j \ge 1$ (equivalently $R_s \ge 1$), then moreover $V_n \ge 1/e$. (The source of the odds theorem also allows $p_j = 1$, with $r_j = \infty$.)

## Expansion

The threshold rule wins exactly when exactly one success occurs among the indices $j \ge s$, which has probability $\prod_{j \ge s} q_j \cdot \sum_{j \ge s} r_j$. Optimality: the problem is monotone, since once the sum of the remaining odds is below one, stopping at a success is at least as good as continuing, and this property persists, so the one-step look-ahead rule is optimal. The bound $V_n \ge R_s e^{-R_s}$ follows from the arithmetic–geometric mean inequality $\prod_{j=s}^n q_j \ge (1 + R_s/m)^{-m} \ge e^{-R_s}$ with $m = n - s + 1$. The uniform bound $1/e$ when $R_s \ge 1$ is a separate, sharper estimate. The secretary example requires the extension allowing $p_1=1$, with $p_j = 1/j$.

Key unstated prerequisites needed before this node is ready for formalization:

- Optimal stopping for sequences of independent indicators, stopping rules adapted to the observations, and monotone stopping problems with the one-step look-ahead principle.
- The probability that exactly one success occurs among independent indicators: $\prod_j q_j \sum_j r_j$.
- The arithmetic–geometric mean inequality and $(1 + R/m)^{-m} \ge e^{-R}$.
- Bruss's 2003 lower bound $V_n \ge 1/e$ when $R_s \ge 1$.

## Depends on

None.

## Proof depends on

None.

## Sources

- F. T. Bruss, “Sum the odds to one and stop”, *The Annals of Probability* 28(3) (2000), 1384–1391, [doi:10.1214/aop/1019160340](https://doi.org/10.1214/aop/1019160340) (Theorem 1, the odds theorem, and Theorem 2(i), the bound $V_n \ge R_s e^{-R_s}$).
- F. T. Bruss, “A note on bounds for the odds theorem of optimal stopping”, *The Annals of Probability* 31(4) (2003), 1859–1861, [doi:10.1214/aop/1068646368](https://doi.org/10.1214/aop/1068646368) (main result as stated in the abstract: $1/e$ is a lower bound for the optimal success probability when $R \ge 1$).
