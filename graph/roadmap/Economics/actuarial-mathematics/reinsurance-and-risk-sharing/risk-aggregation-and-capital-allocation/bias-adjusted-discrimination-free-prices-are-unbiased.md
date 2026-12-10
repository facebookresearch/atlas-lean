# Bias-adjusted discrimination-free prices are unbiased

In the setting of the [discrimination-free insurance price](discrimination-free-insurance-price.md), let $P^*(d)$ be a weighting distribution with $h^*(X) = \int_d \mu(X, d)\, dP^*(d)$ integrable, write $\mu = \mathbb E[Y]$, and let $B^* = \mu - \mathbb E[h^*(X)]$ be the portfolio bias of $h^*$. The uniformly adjusted price is $\pi^{*,u}(X) = h^*(X) + B^*$, and, when $\mathbb E[h^*(X)] \ne 0$, the proportionally adjusted price is $\pi^{*,p}(X) = h^*(X)\, \mu / (\mu - B^*)$. Both are unbiased:

$$\mathbb E[\pi^{*,u}(X)] = \mu \qquad\text{and}\qquad \mathbb E[\pi^{*,p}(X)] = \mu.$$

Both are functions of $X$ alone, so neither uses the discriminatory covariates $D$ for an individual policy.

## Depends on

- [Discrimination-free insurance price](discrimination-free-insurance-price.md): $h^*$ and the weighting distribution $P^*(d)$.

## Proof depends on

The two identities use only linearity of expectation: $\mathbb E[\pi^{*,u}(X)] = \mathbb E[h^*(X)] + B^* = \mu$, and since $\mu - B^* = \mathbb E[h^*(X)] \ne 0$, $\mathbb E[\pi^{*,p}(X)] = \mathbb E[h^*(X)]\, \mu / \mathbb E[h^*(X)]$ $= \mu$.

## Sources

- M. Lindholm, R. Richman, A. Tsanakas and M. V. Wüthrich, "Discrimination-free insurance pricing", *ASTIN Bulletin* 52(1):55–89, 2022, <https://doi.org/10.1017/asb.2021.23>, Section 4, the portfolio bias $B^*$ and equations (4.1) and (4.2).
