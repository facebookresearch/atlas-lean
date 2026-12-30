# Squared regret bound for unconditional regret matching

Let $A$ be a finite nonempty set of actions, $T\ge 1$, and let $u_1,\ldots,u_T\in\mathbb R^A$ be any payoff vectors, with ranges $\Delta_t=\max_{a\in A}u_t(a)-\min_{a\in A}u_t(a)$. In round $t$ play the mixed action $q_t$ that unconditional regret matching gives for the cumulative regrets

$$
C_{t-1}(a)=\sum_{s=1}^{t-1}\Bigl(u_s(a)-\sum_{b\in A}q_s(b)u_s(b)\Bigr),\qquad a\in A,
$$

so $q_t$ is proportional to the positive parts of $C_{t-1}$ if one of them is positive, and uniform otherwise; $q_1$ is uniform. Then

$$
\sum_{a\in A}\max\Bigl\{\frac{C_T(a)}{T},0\Bigr\}^2\le\frac{|A|}{T^2}\sum_{t=1}^T\Delta_t^2.
$$

## Depends on

- [Unconditional regret matching](../../../../../GameTheory/noncooperative-games/no-regret-dynamics/urm.md): the rule depends only on the direction of the regret vector, so cumulative and average regrets give the same mixed action.

## Proof depends on

- [Regret matching meets Blackwell's condition with equality](../../../../../GameTheory/noncooperative-games/no-regret-dynamics/inner-pos-part-mixed-payoff-urm.md): with cost $-u_t(a)$, the regret vector $C_t-C_{t-1}$ of round $t$ is orthogonal to the positive part of $C_{t-1}$. Its entries have absolute value at most $\Delta_t$, so the sum of squares of the positive parts grows by at most $|A|\Delta_t^2$ in round $t$.

## Sources

- M. Lanctot, [*Monte Carlo Sampling and Regret Minimization for Equilibrium Computation and Decision-Making in Large Extensive Form Games*](https://doi.org/10.7939/R3K085), PhD thesis, University of Alberta (2013), deposited version, §4.5, Theorem 2, pp. 51-52, and its proof on pp. 132-133.
