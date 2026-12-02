# Demand for an entrant into an empty quality segment is unbounded

In the setting of the [unique autarky equilibrium with two quality levels](unique-autarky-equilibrium-with-two-qualities.md), with population $N > 0$, income distribution $G$, $0 < L < H$, $\theta_q \in (0, 1)$, $\phi_q(y) = e^{(y - c_q)q - \theta_q}$ and break-even sales $x_q = f_qq/\theta_q$, write $q'$ for the quality other than $q$. For $n_q > 0$ and $n_{q'} > 0$ the aggregate demand for a typical variety of quality $q$ at the common mark-up prices is

$$d_q(n_q, n_{q'}) = N\,\mathbb E\Bigl[\frac{n_q^{\theta_q - 1}\phi_q(y)}{n_q^{\theta_q}\phi_q(y) + n_{q'}^{\theta_{q'}}\phi_{q'}(y)}\Bigr].$$

**Theorem.**

1. For each fixed $n_{q'} > 0$, $d_q(n_q, n_{q'}) \to +\infty$ as $n_q \to 0^+$.
2. *(Derived, under a convention stated here.)* Call a pair $(n_L, n_H)$ of nonnegative numbers a *free-entry equilibrium* if $n_Lx_L + n_Hx_H = N$, every segment with $n_q > 0$ has $d_q = x_q$, and every segment with $n_q = 0$ satisfies the *limit-entrant condition* $\lim_{m \to 0^+}d_q(m, n_{q'}) \le x_q$. Then every free-entry equilibrium has $n_L > 0$ and $n_H > 0$, and there is exactly one.

**Proof.** (1) For $0 < n_q \le 1$ the denominator is at most $\phi_q(y) + n_{q'}^{\theta_{q'}}\phi_{q'}(y)$, so the integrand is at least $n_q^{\theta_q - 1}g(y)$ with $g = \phi_q/(\phi_q + n_{q'}^{\theta_{q'}}\phi_{q'}) \in (0, 1)$. Hence $d_q \ge Nn_q^{\theta_q - 1}\mathbb E[g]$ with $\mathbb E[g] > 0$, which tends to $+\infty$ because $\theta_q < 1$.

(2) $n_Lx_L + n_Hx_H = N > 0$ rules out $n_L = n_H = 0$. If $n_q = 0 < n_{q'}$, the limit in the limit-entrant condition is $+\infty$ by (1), so the condition fails. So $n_L, n_H > 0$, both segments are active, and by the [unique autarky equilibrium with two quality levels](unique-autarky-equilibrium-with-two-qualities.md) there is exactly one such pair.

## Depends on

- [Unique autarky equilibrium with two quality levels](unique-autarky-equilibrium-with-two-qualities.md)

## Proof depends on

- [Unique autarky equilibrium with two quality levels](unique-autarky-equilibrium-with-two-qualities.md)

## Sources

- P. Fajgelbaum, G. M. Grossman and E. Helpman, "Income distribution, product quality, and international trade", *Journal of Political Economy* 119(4):721–765, 2011, <https://doi.org/10.1086/662628>: Section III, p. 732 ("as $n_q$ approaches zero with $n_{q'} > 0$ for some $q' \ne q$, the demand for a typical brand with quality $q$ grows infinitely large ... In equilibrium, some positive number of firms will be active in every segment of the market"), fn. 10, demand (7) on p. 731 and Proposition 1 on p. 733. Part 1 is the source's argument made exact. Part 2 is derived: this page states a free-entry convention for a segment with no firms, the limit-entrant condition. Together with the autarky page, part 2 covers the remaining part of Proposition 1 under that convention. Read in the published version.
