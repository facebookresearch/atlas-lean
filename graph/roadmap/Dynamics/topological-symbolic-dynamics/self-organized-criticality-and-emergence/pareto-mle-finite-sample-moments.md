# Exact finite-sample mean and variance of the Pareto MLE

For i.i.d. continuous Pareto($\alpha, x_{\min}$) observations, the MLE has an exact mean for $n \ge 2$ and an exact variance for $n \ge 3$.

## Statement

Let $x_{\min} > 0$ and $\alpha > 1$, and let $X_1, \dots, X_n$ be i.i.d. continuous random variables with density $p_\alpha(x) = \frac{\alpha - 1}{x_{\min}}(x / x_{\min})^{-\alpha}$ on $[x_{\min}, \infty)$. Put $S_n = \sum_{i=1}^n \ln(X_i / x_{\min})$ (almost surely strictly positive) and $\hat{\alpha}_n = 1 + n / S_n$. Then:

- For $n \ge 2$, $\mathbb{E}[\hat{\alpha}_n] = 1 + \frac{n}{n - 1}(\alpha - 1)$.
- For $n \ge 3$,

$$
\operatorname{Var}(\hat{\alpha}_n) = \frac{n^2 (\alpha - 1)^2}{(n - 1)^2 (n - 2)}.
$$

## Proof idea

By the [exact law](pareto-mle-exact-distribution-and-asymptotic-normality.md), $S_n \sim \mathrm{Gamma}(n, \alpha - 1)$; Gamma-function integration gives $\mathbb{E}[S_n^{-1}] = \frac{\alpha - 1}{n - 1}$ for $n \ge 2$ and $\mathbb{E}[S_n^{-2}] = \frac{(\alpha - 1)^2}{(n - 1)(n - 2)}$ for $n \ge 3$.

## Depends on

- [Continuous Pareto power-law maximum likelihood estimator](pareto-power-law-maximum-likelihood-estimator.md)

## Proof depends on

- [Exact law of the Pareto MLE](pareto-mle-exact-distribution-and-asymptotic-normality.md)

## Sources

- B. M. Hill, ["A simple general approach to inference about the tail of a distribution"](https://doi.org/10.1214/aos/1176343247), *The Annals of Statistics* 3 (1975), no. 5, 1163–1174.
- A. Clauset, C. R. Shalizi, and M. E. J. Newman, ["Power-law distributions in empirical data"](https://doi.org/10.1137/070710111), *SIAM Review* 51 (2009), no. 4, 661–703, Appendix B.2 (arXiv:0706.1062v2, p. 34), the paragraph after Proposition B.4: the mean $(n\alpha - 1)/(n - 1)$ and standard deviation $n(\alpha - 1)/((n - 1)\sqrt{n - 2})$ of $\hat\alpha$.
