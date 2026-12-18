# Continuous Pareto power-law maximum likelihood estimator

Given $n \ge 1$ real observations $x_i \ge x_{\min} > 0$, indexed by $i \in \{0,\ldots,n-1\}$, from the continuous Pareto density $p_\alpha(x) = \frac{\alpha - 1}{x_{\min}}(x / x_{\min})^{-\alpha}$ ($\alpha > 1$) with $\max_i x_i > x_{\min}$, the log-likelihood $\ell(\alpha) = \sum_{i=0}^{n-1}\log p_\alpha(x_i)$ is strictly concave on $(1, \infty)$ and maximized uniquely within that domain by the Hill–Pareto MLE $\hat{\alpha} = 1 + n / S_n \in (1,\infty)$, where $S_n = \sum_{i=0}^{n-1}\log(x_i/x_{\min})$.

## Statement

Fix a lower cutoff $x_{\min} > 0$, an integer $n \ge 1$ and real data points $x_1, \dots, x_n$ with $x_i \ge x_{\min}$ for every $i$ and $x_i > x_{\min}$ for some $i$. For an exponent $\alpha > 1$, let $p_\alpha$ be the Pareto probability density with scale $x_{\min}$ and shape $\alpha - 1$, which for $x \ge x_{\min}$ is

$$
p_\alpha(x) = \frac{\alpha - 1}{x_{\min}} \left(\frac{x}{x_{\min}}\right)^{-\alpha}.
$$

Define the log-likelihood on $(1, \infty)$ and the statistic $S_n$ by

$$
\ell(\alpha) = \sum_{i=1}^n \ln p_\alpha(x_i), \qquad S_n = \sum_{i=1}^n \ln\frac{x_i}{x_{\min}}.
$$

Then $\ell$ is strictly concave on $(1, \infty)$, the point $\hat{\alpha} = 1 + n / S_n$ lies in $(1, \infty)$ and maximizes $\ell$ on $(1, \infty)$, and every maximizer of $\ell$ on $(1, \infty)$ equals $\hat{\alpha}$.

## Sources

- B. M. Hill, ["A simple general approach to inference about the tail of a distribution"](https://doi.org/10.1214/aos/1176343247), *The Annals of Statistics* 3 (1975), no. 5, 1163–1174, Equation (7).
- A. Clauset, C. R. Shalizi, and M. E. J. Newman, ["Power-law distributions in empirical data"](https://doi.org/10.1137/070710111), *SIAM Review* 51 (2009), no. 4, 661–703, Section 3.1, Equation (3.1).
