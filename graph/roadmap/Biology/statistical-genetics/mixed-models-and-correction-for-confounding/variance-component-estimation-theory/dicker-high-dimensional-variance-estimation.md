# Dicker's moment estimators of variance in high-dimensional regression

With a Gaussian design and dimension proportional to sample size, explicit quadratic moment estimators of the noise and signal variances are unbiased, consistent and asymptotically normal without sparsity.

Let $y=X\beta+\varepsilon$ with $X$ an $n\times p$ matrix of independent $N(0,1)$ entries, $\varepsilon\sim N(0,\sigma^2I_n)$ independent of $X$, $\tau^2=\|\beta\|^2$, and let $p/n\to\rho\in(0,\infty)$ with $\tau^2,\sigma^2$ fixed.

**Theorem (Dicker, 2014).** Under the hypotheses above the estimators

$$
\hat\sigma^2=\frac{n+p+1}{n(n+1)}\|y\|^2-\frac{1}{n(n+1)}\|X^\top y\|^2,\qquad \hat\tau^2=\frac{1}{n(n+1)}\|X^\top y\|^2-\frac{p}{n(n+1)}\|y\|^2
$$

are unbiased for $\sigma^2$ and $\tau^2$, and $\sqrt n(\hat\sigma^2-\sigma^2,\hat\tau^2-\tau^2)$ is asymptotically normal with explicit covariance depending on $\rho,\sigma^2,\tau^2$.

## Depends on

None.

## Proof depends on

- [Expected quadratic form of an error vector with scalar second moments](../../../../Probability/linear-models-multivariate/ordinary-least-squares/unbiasedness-of-rss-n-k-in-the-gaussian-free-cla/integral-dot-product.md)
- [A standard Gaussian quadratic form has a weighted chi-square law](../../association-tests/skat-variance-component-test/std-gaussian-map-inner-eq-weighted-chi-s.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Moments of ||y||^2 and ||X'y||^2 under Gaussian design.
2. Unbiased moment estimators.
3. Asymptotic normality and explicit variances.

## Sources

- [L. H. Dicker, *Variance estimation in high-dimensional linear models*, Biometrika 101 (2014), 269-284](https://doi.org/10.1093/biomet/ast065)
