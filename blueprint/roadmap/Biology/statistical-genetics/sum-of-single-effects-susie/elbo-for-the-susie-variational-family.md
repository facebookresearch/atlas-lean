# ELBO for the SuSiE variational family

This page defines the evidence lower bound (ELBO). It is the objective that variational inference maximizes over factored approximations to the posterior of the single effects in the SuSiE regression model.

Let $X \in \mathbb{R}^{n \times p}$, $y \in \mathbb{R}^n$, $L \ge 1$, $\sigma^2 > 0$, $\sigma_{01}^2, \dots, \sigma_{0L}^2 > 0$ and $\pi$ be as in the [Sum of Single Effects (SuSiE) regression model](sum-of-single-effects-susie-regression-model.md). Write $\sigma_0^2 = (\sigma_{01}^2, \dots, \sigma_{0L}^2)$, and let $g_l$ be the single-effect regression (SER) prior of $b_l$, which is the law of $\gamma_l \beta_l$. Let $q = \prod_{l=1}^L q_l$ be a member of the [SuSiE variational family](susie-variational-family.md). Under $q$, the vectors $b_1, \dots, b_L$ are independent and $b_l$ has law $q_l$. $\mathbb{E}_q$ is the expectation under $q$. The term $\log p(y \mid X, b_1, \dots, b_L, \sigma^2)$ is the logarithm of the density at $y$ of $\mathcal{N}_n\bigl(X \sum_l b_l, \sigma^2 I_n\bigr)$. $D_{\mathrm{KL}}(q_l \,\|\, g_l)$ is the Kullback-Leibler divergence from $q_l$ to $g_l$. It equals $\int \log \frac{dq_l}{dg_l}\, dq_l$ when $q_l$ is absolutely continuous with respect to $g_l$, and $+\infty$ otherwise. $p(y, b_1, \dots, b_L \mid X, \sigma^2, \sigma_0^2)$ is the joint density of the response and the effects, which is the likelihood times the prior $\prod_l g_l$. $\log q$ is the log-density of $q$, and both densities in the effects are taken with respect to the prior.

**Definition.** For factors $q_l$ on $\mathbb{R}^p$ with
finite second moments, the evidence lower bound (ELBO) is
$$F(q_1, \dots, q_L; \sigma^2, \sigma_0^2) = \mathbb{E}_q\bigl[\log p(y \mid X, b_1, \dots, b_L, \sigma^2)\bigr] - \sum_{l=1}^L D_{\mathrm{KL}}(q_l \,\|\, g_l) \in [-\infty, \infty),$$
which equals $\mathbb{E}_q[\log p(y, b_1, \dots, b_L \mid X, \sigma^2, \sigma_0^2)] - \mathbb{E}_q[\log q(b_1, \dots, b_L)]$
whenever $q$ has a density with respect to the prior, and is $-\infty$ when some $q_l$ has infinite divergence
from $g_l$.

## Depends on

- [Sum of Single Effects (SuSiE) regression model](sum-of-single-effects-susie-regression-model.md)
- [SuSiE variational family](susie-variational-family.md)

## Proof depends on

None.

## Sources

- G. Wang, A. Sarkar, P. Carbonetto, and M. Stephens, "A Simple New Approach to Variable Selection in Regression, with Application to Genetic Fine Mapping", Journal of the Royal Statistical Society Series B 82 (2020), 1273–1300, <https://doi.org/10.1111/rssb.12388> (PMC10201948). Section 3.1.1 and Appendix B, eqs. (B.2) and (B.6).
