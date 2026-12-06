# Burkholder–Davis–Gundy inequalities for continuous local martingales

For every $p \in (0, \infty)$, there exist universal constants $0 < c_p \le C_p < \infty$ such that for every continuous local martingale $M$ with $M_0 = 0$ and stopping time $\tau$, the $L^p$ norm of $M_\tau^*$ is equivalent to the $L^p$ norm of $\langle M \rangle_\tau^{1/2}$.

Let $p \in (0, \infty)$. Then there exist constants $0 < c_p \le C_p < \infty$, depending only on $p$, such that for every filtered probability space $(\Omega, \mathcal{F}, (\mathcal{F}_t)_{t \ge 0}, \mathbb{P})$ satisfying the usual conditions, every continuous local martingale $M$ with $M_0 = 0$, and every stopping time $\tau$ taking values in $[0, \infty]$, setting $M_\tau^* = \sup_{0 \le t \le \tau} |M_t|$ (taking the supremum over $t < \infty$ on $\{\tau = \infty\}$),

$$
c_p\, \mathbb{E}\bigl[\langle M \rangle_\tau^{p/2}\bigr] \le \mathbb{E}\bigl[(M_\tau^*)^p\bigr] \le C_p\, \mathbb{E}\bigl[\langle M \rangle_\tau^{p/2}\bigr],
$$

where both expectations are taken in $[0, \infty]$. For $p \ge 2$, the proof combines Itô's formula for $|M_t|^p$ (or smooth convex approximations) with Doob's $L^p$ maximal inequality; for $0 < p < 2$, it follows via Lenglart's domination lemma or good-$\lambda$ inequalities.

## Depends on

- [Local martingales and localization](../../../martingales/quadratic-variation-of-continuous-local-martingales/local-martingales-and-localization.md)
- [Quadratic variation of continuous local martingales](../../../martingales/quadratic-variation-of-continuous-local-martingales/quadratic-variation-process-m-for-continuous-loc.md)
- [Doob's $L^p$ maximal inequality](../../../martingales/doob-s-lp-maximal-inequality/doob-lp-maximal-inequality.md)

## Proof depends on

- [Local martingales and localization](../../../martingales/quadratic-variation-of-continuous-local-martingales/local-martingales-and-localization.md)
- [Quadratic variation of continuous local martingales](../../../martingales/quadratic-variation-of-continuous-local-martingales/quadratic-variation-process-m-for-continuous-loc.md)
- [Doob's $L^p$ maximal inequality](../../../martingales/doob-s-lp-maximal-inequality/doob-lp-maximal-inequality.md)
- [Doob's $L^2$ maximal inequality for right-continuous martingales](../../../martingales/stopping-times-and-martingale-problems/doob-l2-maximal-inequality-right-continuous.md)
- [Itô's formula for continuous semimartingales with bounded derivatives](../../it-s-formula/ito-formula-for-continuous-semimartingales-bound.md)
- [Optional stopping theorem in continuous time](../../../martingales/optional-stopping-theorem/stopped-value-ae-eq-cond-exp-of-le-of-co.md)

## Sources

- D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, 3rd ed., Grundlehren der mathematischen Wissenschaften 293, Springer (1999), [Springer](https://link.springer.com/book/10.1007/978-3-662-06400-9), Chapter IV, Section 4, Theorem 4.1.
- I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, 2nd ed., Graduate Texts in Mathematics 113, Springer (1991), [Springer](https://link.springer.com/book/10.1007/978-1-4612-0949-2), Chapter 3, Section 3.3, Theorem 3.3.28.
