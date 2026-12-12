# The fitted intercept is the weighted mean of the adjusted parameters

Let $s\in\mathbb R^q$ be the observed summary and $(\phi_i,s_i)\in\mathbb R\times\mathbb R^q$ the simulated pairs for $i=1,\ldots,m$. Let $(\hat\alpha,\hat\beta)$ be their local-linear fit at $s$ with nonnegative kernel weights $w_i$, assuming its weighted Gram matrix is invertible. For the regression-adjusted values $\phi_i^*=\phi_i-(s_i-s)^\top\hat\beta$, the fitted intercept satisfies

$$
\hat\alpha=\frac{\sum_{i=1}^m w_i\phi_i^*}{\sum_{i=1}^m w_i}.
$$

## Depends on

- [Kernel-weighted local-linear fit](weighted-fit.md)
- [Regression-adjusted parameter sample](adjusted-sample.md)
- [Weighted mean](../../../../../Probability/linear-models-multivariate/weighted-means-and-scatter-matrices/weighted-mean.md)

## Proof depends on

- [Coefficients for an invertible weighted Gram matrix](fit-coefficients.md)

## Sources

- M. A. Beaumont, W. Zhang and D. J. Balding, [*Approximate Bayesian computation in population genetics*](https://doi.org/10.1093/genetics/162.4.2025), *Genetics* **162** (2002), p. 2027, equations (6)–(7).
