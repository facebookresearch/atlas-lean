# Prices that avoid direct and indirect discrimination

In the setting of the [discrimination-free insurance price](discrimination-free-insurance-price.md), with claim $Y$, non-discriminatory covariates $X$ and discriminatory covariates $D$ on a measurable space $(\Omega, \mathcal F)$, let $P^*$ be any probability measure on $(\Omega, \mathcal F)$ with $Y \in L^1(\Omega, \mathcal F, P^*)$, let $Z$ be a random vector, and write $\mu^*(Z) = \mathbb E^*[Y \mid Z]$ for the [conditional expectation](../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md) under $P^*$.

- A price **avoids direct discrimination** if it can be written as $\mu^*(Z) = \mathbb E^*[Y \mid Z]$ for such a $P^*$ and a $\sigma(X)$-measurable $Z$.
- A price $\mu^*(Z)$ that avoids direct discrimination **avoids indirect discrimination** if $Z$ and $D$ are independent under $P^*$.

These are mathematical properties of a price within the model; the measure $P^*$ need not be the measure $P$ that describes the portfolio. For $P^* = P$ and $Z = X$, the unawareness price $\mu(X)$ avoids direct discrimination.

## Depends on

- [Discrimination-free insurance price](discrimination-free-insurance-price.md): the variables $Y$, $X$, $D$.
- [Conditional expectation given a σ-field](../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md): $\mathbb E^*[Y \mid Z]$.

## Proof depends on

This page gives a definition; there is no proof.

## Sources

- M. Lindholm, R. Richman, A. Tsanakas and M. V. Wüthrich, "Discrimination-free insurance pricing", *ASTIN Bulletin* 52(1):55–89, 2022, <https://doi.org/10.1017/asb.2021.23>, Section 2.3, Definitions 10 and 12, and Remark 11(b).
