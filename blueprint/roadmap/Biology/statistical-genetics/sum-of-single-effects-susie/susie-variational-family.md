# SuSiE variational family

This page defines the class of approximate posterior distributions that variational inference for the SuSiE regression model uses. The Iterative Bayesian Stepwise Selection (IBSS) algorithm searches this class.

In the [Sum of Single Effects (SuSiE) regression model](sum-of-single-effects-susie-regression-model.md), there are $L \ge 1$ single-effect components and $p$ explanatory variables. The effects are the random vectors $b_1, \dots, b_L \in \mathbb{R}^p$, where each $b_l = \gamma_l \beta_l$ has at most one nonzero coordinate. A distribution $q$ on $(b_1, \dots, b_L)$ is a probability distribution on $(\mathbb{R}^p)^L$. Each factor $q_l$ is a probability distribution on $\mathbb{R}^p$, and it is the law of $b_l$ under $q$.

**Definition.** The **SuSiE variational family** consists of distributions on $(b_1, \dots, b_L)$ that factor across
effects,
$$q(b_1, \dots, b_L) = \prod_{l=1}^L q_l(b_l),$$
without requiring factorization across coordinates within each $q_l$.

## Depends on

- [Sum of Single Effects (SuSiE) regression model](sum-of-single-effects-susie-regression-model.md)

## Proof depends on

None.

## Sources

- G. Wang, A. Sarkar, P. Carbonetto, and M. Stephens, "A Simple New Approach to Variable Selection in Regression, with Application to Genetic Fine Mapping", Journal of the Royal Statistical Society Series B 82 (2020), 1273–1300, <https://doi.org/10.1111/rssb.12388> (PMC10201948). Section 3.1.1, eq. (3.7).
