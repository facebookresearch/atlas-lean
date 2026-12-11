# Hulten's theorem at an efficient equilibrium

In a [production network with markups](production-network-with-markups.md), let the equilibrium at $(A, \mu)$ have no markups, $\mu = (1, \dots, 1)$. Assume the hypotheses of [aggregation with markups](aggregation-with-markups.md), and that the Domar weights $\lambda_i$ are differentiable in $\log \mu$ near this point.

**Theorem.** At this equilibrium, for every producer $k$,

$$\frac{\partial \log Y}{\partial \log A_k} = \lambda_k, \qquad \frac{\partial \log Y}{\partial \log \mu_k} = 0.$$

**Proof.**

- *Weights at $\mu = 1$.* $\tilde\Omega = \operatorname{diag}(\mu)\Omega = \Omega$, so $\tilde\Psi = \Psi$ and $\tilde\lambda^{\top} = b^{\top}\Psi = \lambda^{\top}$. In particular $\tilde\Lambda_f = \Lambda_f$.
- *Income identity.* Nominal GDP is the household's income, $\sum_j p_j c_j = \sum_f w_f L_f + \sum_i \pi_i$. Dividing by GDP and using $\pi_i = (1 - 1/\mu_i)\, p_i y_i$, at every $(A, \mu)$,

    $$\sum_f \Lambda_f = 1 - \sum_i \Bigl(1 - \frac{1}{\mu_i}\Bigr)\lambda_i.$$

- *Productivity shocks.* Differentiating the identity in $\log A_k$ at $\mu = 1$ gives $\sum_f \partial \Lambda_f/\partial \log A_k = 0$, since every factor $1 - 1/\mu_i$ vanishes there. Hence

    $$\sum_f \tilde\Lambda_f\, \frac{\partial \log \Lambda_f}{\partial \log A_k} = \sum_f \frac{\partial \Lambda_f}{\partial \log A_k} = 0,$$

    and the first formula of aggregation with markups gives $\partial \log Y/\partial \log A_k = \tilde\lambda_k = \lambda_k$.

- *Markup shocks.* Differentiating the identity in $\log \mu_k$ at $\mu = 1$, only the term $(1 - 1/\mu_k)\lambda_k$ contributes, with derivative $\lambda_k$. So $\sum_f \partial \Lambda_f/\partial \log \mu_k = -\lambda_k$, and the second formula gives

    $$\frac{\partial \log Y}{\partial \log \mu_k} = -\lambda_k - (-\lambda_k) = 0. \qquad \blacksquare$$

## Depends on

- [Production network with markups](production-network-with-markups.md)

## Proof depends on

- [Aggregation with markups](aggregation-with-markups.md)

## Sources

- D. R. Baqaee and E. Farhi, "Productivity and misallocation in general equilibrium", *The Quarterly Journal of Economics* 135(1):105–163, 2020, <https://doi.org/10.1093/qje/qjz030>: Section 2.3, Corollary 1 (Hulten). Locators are to the revised working paper (NBER Working Paper 24007, revised October 2020), whose text was read; the published numbering was not checked. Page 14.
