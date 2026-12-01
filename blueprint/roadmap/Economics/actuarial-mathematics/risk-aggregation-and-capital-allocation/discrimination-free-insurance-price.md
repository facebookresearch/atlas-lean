# Discrimination-free insurance price

On a probability space $(\Omega, \mathcal F, P)$ let $Y$ be a policyholder's claim, $D$ the vector of discriminatory covariates (protected characteristics such as gender, the split being given exogenously, for instance by a legislator) and $X$ the vector of non-discriminatory covariates, with $Y, X, D \in L^2(\Omega, \mathcal F, P)$. The best-estimate price is $\mu(X, D) = \mathbb E[Y \mid X, D]$ and the unawareness price is $\mu(X) = \mathbb E[Y \mid X]$. A discrimination-free price for $Y$ with respect to $X$ is

$$h^*(X) = \int_d \mu(X, d)\,dP^*(d),$$

where $P^*(d)$ is a distribution on the range of $D$, for example the portfolio marginal $P(d)$. It averages best-estimate prices over the discriminatory covariates with weights that do not depend on $X$, so it uses neither $D$ directly nor any inference of $D$ from $X$, whereas the unawareness price, $\int_d \mu(X, d)\,dP(d \mid X)$, infers $D$ from $X$ whenever the two are dependent.

## Depends on

- [Conditional expectation given a σ-field](../../../Probability/foundations/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md): best-estimate and unawareness prices are conditional expectations.

## Proof depends on

This page gives a definition; there is no proof.

## Sources

- M. Lindholm, R. Richman, A. Tsanakas and M. V. Wüthrich, "Discrimination-free insurance pricing", *ASTIN Bulletin* 52(1):55–89, 2022, <https://doi.org/10.1017/asb.2021.23>, Section 2.1, Definitions 2, 4 and 6, and (2.2).
