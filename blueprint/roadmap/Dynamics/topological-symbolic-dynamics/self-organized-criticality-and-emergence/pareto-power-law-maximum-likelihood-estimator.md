# Continuous Pareto power-law maximum likelihood estimator

Given $n \ge 1$ observations $x_i \ge x_{\min} > 0$ from the continuous Pareto density $p_\alpha(x) = \frac{\alpha - 1}{x_{\min}}(x / x_{\min})^{-\alpha}$ ($\alpha > 1$) with $\max_i x_i > x_{\min}$, the log-likelihood is strictly concave on $(1, \infty)$ and maximized uniquely by the Hill–Pareto MLE $\hat{\alpha} = 1 + n / S_n$.

## Statement

Fix a lower cutoff $x_{\min} > 0$. For exponent $\alpha > 1$, the continuous power-law (Type I Pareto) probability density on $[x_{\min}, \infty)$ is

$$
p_\alpha(x) = \frac{\alpha - 1}{x_{\min}} \left(\frac{x}{x_{\min}}\right)^{-\alpha} \qquad (x \ge x_{\min}),
$$

with complementary cumulative distribution function $\mathbb{P}_\alpha(X \ge x) = (x / x_{\min})^{-(\alpha - 1)}$. Given $n \ge 1$ real data points $x_1, \dots, x_n \ge x_{\min}$, define the log-likelihood on $(1, \infty)$:

$$
\ell(\alpha) = \sum_{i=1}^n \ln p_\alpha(x_i) = n \ln(\alpha - 1) - n \ln x_{\min} - \alpha \sum_{i=1}^n \ln\!\left(\frac{x_i}{x_{\min}}\right).
$$

Put $S_n = \sum_{i=1}^n \ln(x_i / x_{\min}) \ge 0$.

1. (**Unique global maximum.**) If $S_n > 0$ (equivalently, $\max_{1 \le i \le n} x_i > x_{\min}$), then $\ell$ is strictly concave on $(1, \infty)$ and attains its unique global maximum at

    $$
    \hat{\alpha} = 1 + n \left(\sum_{i=1}^n \ln\frac{x_i}{x_{\min}}\right)^{-1} \in (1, \infty).
    $$

2. (**Degenerate boundary case.**) If $S_n = 0$ (all $x_i = x_{\min}$), then $\ell(\alpha) = n\ln(\alpha - 1) - n\ln x_{\min}$ is strictly increasing on $(1, \infty)$ and has no finite maximum.

## Proof idea

Differentiating $\ell(\alpha)$ twice on $(1, \infty)$ gives $\ell'(\alpha) = \frac{n}{\alpha - 1} - S_n$ and $\ell''(\alpha) = -\frac{n}{(\alpha - 1)^2} < 0$. Thus $\ell$ is strictly concave on $(1, \infty)$. When $S_n > 0$, the unique stationary point $\ell'(\hat{\alpha}) = 0$ solves $\hat{\alpha} - 1 = n / S_n > 0$, giving the unique global maximizer $\hat{\alpha} = 1 + n / S_n$. When $S_n = 0$, $\ell'(\alpha) = n / (\alpha - 1) > 0$ everywhere on $(1, \infty)$.

## Depends on

- [Mean value theorem for real functions](../../../Analysis/real-functions/differential-calculus/mean-value-theorem.md)

## Proof depends on

- [Mean value theorem for real functions](../../../Analysis/real-functions/differential-calculus/mean-value-theorem.md)

## Sources

- B. M. Hill, ["A simple general approach to inference about the tail of a distribution"](https://doi.org/10.1214/aos/1176343247), *The Annals of Statistics* 3 (1975), no. 5, 1163–1174, Equation (7).
- A. Clauset, C. R. Shalizi, and M. E. J. Newman, ["Power-law distributions in empirical data"](https://doi.org/10.1137/070710111), *SIAM Review* 51 (2009), no. 4, 661–703, Section 3.1, Equation (3.1).
