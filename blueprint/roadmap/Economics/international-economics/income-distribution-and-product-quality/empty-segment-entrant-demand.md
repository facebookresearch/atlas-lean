# Demand for an entrant into an empty quality segment is unbounded

In the setting of the [unique autarky equilibrium with two quality levels](unique-autarky-equilibrium-with-two-qualities.md), with population $N > 0$, income distribution $G$, $0 < L < H$, $\theta_q \in (0, 1)$, $\phi_q(y) = e^{(y - c_q)q - \theta_q}$ and break-even sales $x_q = f_qq/\theta_q$, write $q'$ for the quality other than $q$. For $n_q > 0$ and $n_{q'} > 0$ the aggregate demand for a typical variety of quality $q$ at the common mark-up prices is

$$d_q(n_q, n_{q'}) = N\,\mathbb E\Bigl[\frac{n_q^{\theta_q - 1}\phi_q(y)}{n_q^{\theta_q}\phi_q(y) + n_{q'}^{\theta_{q'}}\phi_{q'}(y)}\Bigr].$$

**Theorem.** For each fixed $n_{q'} > 0$, $d_q(n_q, n_{q'}) \to +\infty$ as $n_q \to 0^+$.

**Proof.** For $0 < n_q \le 1$ the denominator is at most $\phi_q(y) + n_{q'}^{\theta_{q'}}\phi_{q'}(y)$, so the integrand is at least $n_q^{\theta_q - 1}g(y)$ with $g = \phi_q/(\phi_q + n_{q'}^{\theta_{q'}}\phi_{q'}) \in (0, 1)$. Hence $d_q \ge Nn_q^{\theta_q - 1}\mathbb E[g]$ with $\mathbb E[g] > 0$, which tends to $+\infty$ because $\theta_q < 1$.

## Depends on

- [Unique autarky equilibrium with two quality levels](unique-autarky-equilibrium-with-two-qualities.md)

## Proof depends on

None beyond the statement prerequisites.

## Sources

- P. Fajgelbaum, G. M. Grossman and E. Helpman, "Income distribution, product quality, and international trade", *Journal of Political Economy* 119(4):721–765, 2011, <https://doi.org/10.1086/662628>: Section III, p. 732 ("as $n_q$ approaches zero with $n_{q'} > 0$ for some $q' \ne q$, the demand for a typical brand with quality $q$ grows infinitely large ... In equilibrium, some positive number of firms will be active in every segment of the market"), fn. 10, demand (7) on p. 731 and Proposition 1 on p. 733. The statement is the source's argument made exact. Read in the published version.
