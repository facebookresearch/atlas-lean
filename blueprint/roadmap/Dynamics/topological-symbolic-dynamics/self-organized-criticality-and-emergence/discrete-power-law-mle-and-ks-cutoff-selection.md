# Discrete power-law MLE and Kolmogorov–Smirnov cutoff selection

For integer data $x_i \ge x_{\min} \in \mathbb{Z}_{\ge 1}$, the discrete power-law PMF $p_\alpha(k) = k^{-\alpha} / \zeta(\alpha, x_{\min})$ ($\alpha > 1$) yields a unique Hurwitz-zeta MLE $\hat{\alpha}$. When $x_{\min}$ is unknown, Clauset–Shalizi–Newman selects $\hat{x}_{\min}$ by minimizing the Kolmogorov–Smirnov tail distance.

## Definition

1. (**Discrete power-law family and score equation.**) For an integer lower cutoff $x_{\min} \in \mathbb{Z}_{\ge 1}$ and exponent $\alpha > 1$, the **Hurwitz zeta function** is $\zeta(\alpha, x_{\min}) = \sum_{k \ge x_{\min}} k^{-\alpha} > 0$, and the **discrete power-law (zeta) probability mass function** on $\mathbb{Z}_{\ge x_{\min}}$ is

    $$
    p_\alpha(k) = \frac{k^{-\alpha}}{\zeta(\alpha, x_{\min})} \qquad (k \in \mathbb{Z},\; k \ge x_{\min}).
    $$

    Given integer observations $x_1, \dots, x_n \ge x_{\min}$ with $\max_i x_i > x_{\min}$, write $\zeta'(\alpha, x_{\min}) = \partial_\alpha \zeta(\alpha, x_{\min})$. Maximizing the log-likelihood

    $$
    \ell(\alpha) = -\alpha \sum_{i=1}^n \ln x_i - n \ln \zeta(\alpha, x_{\min})
    $$

    over $\alpha > 1$ defines the **discrete power-law MLE** $\hat{\alpha} \in (1, \infty)$ as the solution of the score equation (unique by strict concavity of $\ell$, Clauset–Shalizi–Newman Eq. (3.4))

    $$
    \frac{\zeta'(\hat{\alpha}, x_{\min})}{\zeta(\hat{\alpha}, x_{\min})} = -\frac{1}{n} \sum_{i=1}^n \ln x_i.
    $$

2. (**Kolmogorov–Smirnov lower-cutoff selection.**) Given a full dataset $z_1, \dots, z_N$ and any candidate cutoff $x_{\min}$ with tail subsample $T(x_{\min}) = \{z_i : z_i \ge x_{\min}\}$ of size $n(x_{\min}) \ge 1$ containing at least two distinct values, let $S_{x_{\min}}(x)$ be the empirical CDF on $T(x_{\min})$ and $P_{\hat{\alpha}(x_{\min}), x_{\min}}(x)$ the fitted power-law CDF (continuous or discrete) using the MLE $\hat{\alpha}(x_{\min})$. The **Clauset–Shalizi–Newman KS distance** is

    $$
    D(x_{\min}) = \sup_{x \ge x_{\min}} \bigl|S_{x_{\min}}(x) - P_{\hat{\alpha}(x_{\min}), x_{\min}}(x)\bigr|,
    $$

    and an estimated scaling cutoff $\hat{x}_{\min}$ is a minimizer of $D(x_{\min})$ over admissible candidate cutoffs in the sample.

## Depends on

- [Continuous Pareto power-law maximum likelihood estimator](pareto-power-law-maximum-likelihood-estimator.md)

## Proof depends on

None.

## Sources

- A. Clauset, C. R. Shalizi, and M. E. J. Newman, ["Power-law distributions in empirical data"](https://doi.org/10.1137/070710111), *SIAM Review* 51 (2009), no. 4, 661–703, Section 3.1, Equations (3.4)–(3.5), and Section 3.3, Equation (3.9).
