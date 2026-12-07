# Sum of Single Effects (SuSiE) regression model

This page sets out the Sum of Single Effects (SuSiE) regression model. It is a Bayesian model for variable selection in linear regression of a response on many explanatory variables, which can be highly correlated, as in genetic fine-mapping.

Let $X \in \mathbb{R}^{n \times p}$ be a design matrix, $y \in \mathbb{R}^n$ a response vector,
$L \ge 1$ the number of single-effect components, $\sigma^2 > 0$ the residual variance,
$\sigma_{01}^2, \dots, \sigma_{0L}^2 > 0$ prior effect variances, and $\pi \in \Delta_{p-1}$
a vector of prior inclusion probabilities with $\pi_j > 0$ for all $j = 1, \dots, p$.

Here $\Delta_{p-1} = \{\pi \in \mathbb{R}^p : \pi_j \ge 0 \text{ for all } j,\ \sum_{j=1}^p \pi_j = 1\}$ is the probability simplex, and $\pi_j$ is the prior probability that variable $j$ is the effect variable of a component. $\operatorname{Multinomial}(1, \pi)$ is the law of the class counts when one sample is drawn with class probabilities $\pi$. So it is the law of a vector $\gamma \in \{0, 1\}^p$ with exactly one entry equal to $1$, and that entry is entry $j$ with probability $\pi_j$. $\mathcal{N}_r(\mu, \Sigma)$ is the $r$-variate normal law with mean $\mu$ and covariance $\Sigma$, and $\mathcal{N}(0, \sigma_{0l}^2)$ is the univariate normal law with mean $0$ and variance $\sigma_{0l}^2$. $I_n$ is the $n \times n$ identity matrix. In the model, $b \in \mathbb{R}^p$ is the vector of regression coefficients, $e \in \mathbb{R}^n$ is the noise, and for each component $l$, $\gamma_l \in \{0,1\}^p$ is its selector, $\beta_l \in \mathbb{R}$ is its effect size and $b_l \in \mathbb{R}^p$ is its single-effect vector.

**Definition.** The **Sum of Single Effects (SuSiE)** regression model specifies
$$y = X b + e, \qquad e \sim \mathcal{N}_n(0, \sigma^2 I_n), \qquad b = \sum_{l=1}^L b_l,$$
where
$$b_l = \gamma_l \beta_l, \qquad \gamma_l \sim \operatorname{Multinomial}(1, \pi), \qquad \beta_l \sim \mathcal{N}(0, \sigma_{0l}^2),$$
and the $2L + 1$ random elements $\gamma_1, \beta_1, \dots, \gamma_L, \beta_L, e$ are mutually independent: within each
component the selector $\gamma_l$ is drawn independently of the effect size $\beta_l$, the pairs
$(\gamma_l, \beta_l)$ are independent across $l$, and the noise $e$ is independent of all of them. Equivalently,
given $b_1, \dots, b_L$, the response has law $y \mid b_1, \dots, b_L \sim \mathcal{N}_n\bigl(X \sum_{l} b_l, \sigma^2 I_n\bigr)$.
Each $b_l$ has at most one nonzero coordinate; its law $g_l$, the law of $\gamma_l \beta_l$ with $\gamma_l$ and
$\beta_l$ independent as above, is the single-effect regression (SER) prior with variance $\sigma_{0l}^2$.

## Depends on

- [Multinomial distribution](../../../Probability/distributions/discrete/multinomial-distribution/multinomial.md)

## Proof depends on

None.

## Sources

- G. Wang, A. Sarkar, P. Carbonetto, and M. Stephens, "A Simple New Approach to Variable Selection in Regression, with Application to Genetic Fine Mapping", Journal of the Royal Statistical Society Series B 82 (2020), 1273–1300, <https://doi.org/10.1111/rssb.12388> (PMC10201948). Section 3, eqs. (3.1)–(3.6).
