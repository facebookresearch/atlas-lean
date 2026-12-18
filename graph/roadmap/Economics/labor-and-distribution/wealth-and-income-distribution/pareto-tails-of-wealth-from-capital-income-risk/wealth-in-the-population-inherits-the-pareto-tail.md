
# Wealth in the population inherits the Pareto tail

Let $W \ge 0$ be a random variable with $\mathbb P(W > x) \sim k\, x^{-\mu}$ as $x \to \infty$, for some $k > 0$ and $\mu > 0$. Let $(R, Y)$ be independent of $W$ and take finitely many values $(r_i, y_j)$ with probabilities $\pi_{ij}$, and write $\pi_i = \sum_j \pi_{ij}$. For each $i$, let $\tau \mapsto \sigma_w(r_i, \tau) > 0$ and $\tau \mapsto \sigma_y(r_i, \tau)$ be continuous on $[0, T]$. As in the [intergenerational wealth recursion](intergenerational-wealth-recursion-with-random-returns.md), let the population wealth have survival function

$$\bar F(x) = \frac{1}{T} \int_0^T \sum_{i, j} \pi_{ij}\, \mathbb P\bigl( \sigma_w(r_i, \tau)\, W + \sigma_y(r_i, \tau)\, y_j > x \bigr)\, d\tau.$$

Then

$$x^\mu\, \bar F(x) \to k \sum_i \pi_i\, \frac{1}{T} \int_0^T \sigma_w(r_i, \tau)^\mu\, d\tau \in (0, \infty),$$

so the population wealth has a Pareto tail with the same exponent $\mu$.

## Depends on

- [Intergenerational wealth recursion with random returns](intergenerational-wealth-recursion-with-random-returns.md)

## Proof depends on

- Mathlib (pinned), `MeasureTheory.tendsto_integral_of_dominated_convergence` and `MeasureTheory.tendsto_integral_filter_of_dominated_convergence` in `Mathlib/MeasureTheory/Integral/DominatedConvergence.lean`: dominated convergence for the integral over ages.

*Pointwise limit.* Fix $(i, j, \tau)$ and write $c = \sigma_w(r_i, \tau) > 0$ and $d = \sigma_y(r_i, \tau)\, y_j$. For $x > d$,

$$x^\mu\, \mathbb P(cW + d > x) = \Bigl( \frac{x}{(x - d)/c} \Bigr)^{\mu} \Bigl(\frac{x - d}{c}\Bigr)^{\mu} \mathbb P\Bigl(W > \frac{x - d}{c}\Bigr) \to c^\mu\, k.$$

*Domination.* By continuity on the compact $[0, T]$, there are $0 < c_- \le c \le c_+$ and $|d| \le D$ for all $(i, j, \tau)$. There is $z_0$ with $\mathbb P(W > z) \le 2k\, z^{-\mu}$ for $z \ge z_0$. For $x \ge \max(2D, 2 c_+ z_0)$, $(x - d)/c \ge x/(2c_+) \ge z_0$, so

$$x^\mu\, \mathbb P(cW + d > x) \le 2k\, (2c_+)^\mu.$$

Dominated convergence in $\tau$, and the finite sum over $(i, j)$, give the limit. It is positive because $\sigma_w > 0$.

## Sources
- J. Benhabib, A. Bisin and S. Zhu, "The distribution of wealth and fiscal policy in economies with finitely lived agents", *Econometrica* 79(1):123–157, 2011, <https://doi.org/10.3982/ECTA8416> (version read: the typeset journal article): Section 3.2, the population distribution and Theorem 2, and its proof in Appendix B. The source states Theorem 2 for its Markov economy; this page states it with $W$ independent of $(R, Y)$, as in the i.i.d. case, and with finitely many states, as in the source.
