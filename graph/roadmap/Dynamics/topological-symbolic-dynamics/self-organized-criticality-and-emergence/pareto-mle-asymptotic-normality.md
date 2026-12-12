# Consistency and asymptotic normality of the Pareto MLE

For i.i.d. continuous Pareto($\alpha, x_{\min}$) observations, the MLE converges almost surely to $\alpha$ and is asymptotically normal with variance $(\alpha - 1)^2 / n$.

## Statement

Let $x_{\min} > 0$ and $\alpha > 1$, and let $X_1, \dots, X_n$ be i.i.d. continuous random variables with density $p_\alpha(x) = \frac{\alpha - 1}{x_{\min}}(x / x_{\min})^{-\alpha}$ on $[x_{\min}, \infty)$. Put $S_n = \sum_{i=1}^n \ln(X_i / x_{\min})$ (almost surely strictly positive) and $\hat{\alpha}_n = 1 + n / S_n$. Then as $n \to \infty$, $\hat{\alpha}_n \xrightarrow{\mathrm{a.s.}} \alpha$ and

$$
\sqrt{n}\, (\hat{\alpha}_n - \alpha) \xrightarrow{d} \mathcal{N}\bigl(0,\, (\alpha - 1)^2\bigr).
$$

## Proof idea

By the [exact law](pareto-mle-exact-distribution-and-asymptotic-normality.md), the $Y_i$ are i.i.d. with mean $\mu_Y = (\alpha - 1)^{-1}$ and variance $\mu_Y^2$. The strong law gives $S_n / n \to \mu_Y$ a.s., and the central limit theorem with the delta method for $g(u) = 1 + 1/u$, $g'(\mu_Y) = -(\alpha - 1)^2$, gives the normal limit.

## Depends on

- [Continuous Pareto power-law maximum likelihood estimator](pareto-power-law-maximum-likelihood-estimator.md)

## Proof depends on

- [Exact law of the Pareto MLE](pareto-mle-exact-distribution-and-asymptotic-normality.md)

## Sources

- B. M. Hill, ["A simple general approach to inference about the tail of a distribution"](https://doi.org/10.1214/aos/1176343247), *The Annals of Statistics* 3 (1975), no. 5, 1163–1174.
- A. Clauset, C. R. Shalizi, and M. E. J. Newman, ["Power-law distributions in empirical data"](https://doi.org/10.1137/070710111), *SIAM Review* 51 (2009), no. 4, 661–703, Appendix B.2 (arXiv:0706.1062v2, p. 33), Propositions B.2 (almost sure convergence) and B.4 (asymptotic normality with variance $(\alpha - 1)^2/n$).
