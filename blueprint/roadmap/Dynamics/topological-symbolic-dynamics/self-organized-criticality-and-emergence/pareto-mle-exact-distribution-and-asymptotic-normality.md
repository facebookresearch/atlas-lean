# Exact law of the Pareto MLE

For i.i.d. continuous Pareto($\alpha, x_{\min}$) observations, the log-excesses are exponential, so $2(\alpha - 1) S_n \sim \chi^2_{2n}$ and the MLE minus one has an inverse-gamma law.

## Statement

Let $x_{\min} > 0$ and $\alpha > 1$, and let $X_1, \dots, X_n$ be i.i.d. continuous random variables with density $p_\alpha(x) = \frac{\alpha - 1}{x_{\min}}(x / x_{\min})^{-\alpha}$ on $[x_{\min}, \infty)$. Put $S_n = \sum_{i=1}^n \ln(X_i / x_{\min})$ (almost surely strictly positive) and $\hat{\alpha}_n = 1 + n / S_n$. Then the variables $Y_i = \ln(X_i / x_{\min})$ are i.i.d. $\mathrm{Exp}(\alpha - 1)$, so $S_n \sim \mathrm{Gamma}(n, \alpha - 1)$ and $2(\alpha - 1) S_n \sim \chi^2_{2n}$ (equivalently, $\hat{\alpha}_n - 1$ follows an inverse-gamma law with shape $n$ and scale $n(\alpha - 1)$).

## Proof idea

For $y \ge 0$, $\mathbb{P}(Y_i \ge y) = \mathbb{P}(X_i \ge x_{\min} e^y) = e^{-(\alpha - 1) y}$, so $Y_i \sim \mathrm{Exp}(\alpha - 1)$ i.i.d., and $S_n = \sum_i Y_i$ has the $\mathrm{Gamma}(n, \alpha - 1)$ law.

## Depends on

- [Continuous Pareto power-law maximum likelihood estimator](pareto-power-law-maximum-likelihood-estimator.md)

## Proof depends on

- [Continuous Pareto power-law maximum likelihood estimator](pareto-power-law-maximum-likelihood-estimator.md)

## Sources

- B. M. Hill, ["A simple general approach to inference about the tail of a distribution"](https://doi.org/10.1214/aos/1176343247), *The Annals of Statistics* 3 (1975), no. 5, 1163–1174.
- A. Clauset, C. R. Shalizi, and M. E. J. Newman, ["Power-law distributions in empirical data"](https://doi.org/10.1137/070710111), *SIAM Review* 51 (2009), no. 4, 661–703, Appendix B.2 (arXiv:0706.1062v2, pp. 33–34): $\ln(x/x_{\min})$ is exponential with rate $\alpha - 1$ (proof of Proposition B.2), and $(\hat\alpha - 1)/n$ has an inverse gamma distribution with shape $n$ and scale $\alpha - 1$ (the paragraph after Proposition B.4).
