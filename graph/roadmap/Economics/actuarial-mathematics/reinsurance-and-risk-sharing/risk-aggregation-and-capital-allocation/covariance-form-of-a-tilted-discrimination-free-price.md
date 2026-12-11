# Covariance form of a tilted discrimination-free price

In the setting of the [discrimination-free insurance price](discrimination-free-insurance-price.md), let $\zeta(t) = \mathbb E[\mu(X, t)]$ for $t$ in the range of $D$, and let $\beta \in \mathbb R$ with $\mathbb E[e^{\beta\zeta(D)}] < \infty$ and $\mathbb E\bigl[\zeta(D)\, e^{\beta\zeta(D)}\bigr]$ $= \mathbb E[Y]\, \mathbb E[e^{\beta\zeta(D)}]$, so that the weighting distribution $dP^*(d) = w(d)\, dP_D(d)$ with $w(D) = e^{\beta\zeta(D)}/\mathbb E[e^{\beta\zeta(D)}]$ makes the discrimination-free price unbiased. For $x$ such that $\mu(x, D)$ and $\mu(x, D)\, w(D)$ are integrable, the tilted price $\pi(x) = h^*(x) = \mathbb E[\mu(x, D)\, w(D)]$ satisfies

$$\pi(x) = \mathbb E[\mu(x, D)] + \operatorname{Cov}\bigl(\mu(x, D), w(D)\bigr),$$

where $\mathbb E[\mu(x, D)] = h(x)$ is the discrimination-free price with the portfolio weighting $P^*(d) = P_D$.

## Depends on

- [Discrimination-free insurance price](discrimination-free-insurance-price.md): $\mu(x, d)$, $h$ and $h^*$.

## Proof depends on

The identity uses only linearity of expectation: $\mathbb E[w(D)] = 1$, so $\operatorname{Cov}(\mu(x, D), w(D))$ $= \mathbb E[\mu(x, D) w(D)] - \mathbb E[\mu(x, D)]$, and $\int_d \mu(x, d)\, w(d)\, dP_D(d) = \mathbb E[\mu(x, D) w(D)]$ with $P_D$ the law of $D$.

## Sources

- M. Lindholm, R. Richman, A. Tsanakas and M. V. Wüthrich, "Discrimination-free insurance pricing", *ASTIN Bulletin* 52(1):55–89, 2022, <https://doi.org/10.1017/asb.2021.23>, Section 4, problem (4.3), the solution and equation (4.4), and the display after it.
