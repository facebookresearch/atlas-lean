# Additive best-estimate prices give an unbiased discrimination-free price

In the setting of the [discrimination-free insurance price](discrimination-free-insurance-price.md), suppose the best-estimate price is additive: there are measurable functions $\mu_1, \mu_2$ with $\mu_1(X)$ and $\mu_2(D)$ integrable and $\mu(x, d) = \mu_1(x) + \mu_2(d)$ for all $x, d$, where $\mu(X, D) = \mathbb E[Y \mid X, D]$. Let $h(X) = \int_d \mu(X, d)\, dP(d)$ be the discrimination-free price whose weighting distribution is the portfolio law $P(d)$ of $D$. Then

$$h(X) = \mu_1(X) + \mathbb E[\mu_2(D)] \qquad\text{and}\qquad \mathbb E[h(X)] = \mathbb E[Y].$$

## Depends on

- [Discrimination-free insurance price](discrimination-free-insurance-price.md): $\mu(X, D)$, $h^*$ and the weighting distribution.

## Proof depends on

- [The conditional expectation has the integrals of the function over the conditioning σ-field](../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/set-integral-cond-exp.md): applied to the whole space, which belongs to $\sigma(X, D)$, it gives $\mathbb E[\mu(X, D)] = \mathbb E[Y]$. For each $x$, $h(x) = \int_d \bigl(\mu_1(x) + \mu_2(d)\bigr)\, dP(d)$ $= \mu_1(x) + \mathbb E[\mu_2(D)]$, since $\mu_2(D)$ is integrable and $P(d)$ is the law of $D$. Hence $\mathbb E[h(X)] = \mathbb E[\mu_1(X)] + \mathbb E[\mu_2(D)]$ $= \mathbb E[\mu(X, D)] = \mathbb E[Y]$.

## Sources

- M. Lindholm, R. Richman, A. Tsanakas and M. V. Wüthrich, "Discrimination-free insurance pricing", *ASTIN Bulletin* 52(1):55–89, 2022, <https://doi.org/10.1017/asb.2021.23>, Section 2.2 (the additive case, after Example 8).
