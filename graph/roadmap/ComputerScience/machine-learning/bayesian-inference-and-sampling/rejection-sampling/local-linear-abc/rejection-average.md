# The local-constant indicator fit is the rejection average

Let $s\in\mathbb R^q$ be the observed summary and $(\phi_i,s_i)\in\mathbb R\times\mathbb R^q$ the simulated pairs for $i=1,\ldots,m$. Fix a tolerance $\delta>0$. In the kernel-weighted fit, constrain the slope to zero and use the indicator weights $w_i=1$ for $i\in A$ and $w_i=0$ otherwise, where

$$
A=\{i:\lVert s_i-s\rVert_2\le\delta\}.
$$

If $A$ is nonempty, the fitted intercept is the rejection-sampling estimate of the posterior mean: it is the ordinary average of the accepted parameters,

$$
\hat\alpha=\frac{1}{|A|}\sum_{i\in A}\phi_i.
$$

## Depends on

- [Kernel-weighted local-linear fit](weighted-fit.md)
- [Weighted mean](../../../../../Probability/linear-models-multivariate/weighted-means-and-scatter-matrices/weighted-mean.md)

## Proof depends on

- [The bias-variance split of a weighted quadratic form](../../../../../Probability/linear-models-multivariate/weighted-means-and-scatter-matrices/sum-mul-quad-sub-eq.md)

## Sources

- M. A. Beaumont, W. Zhang and D. J. Balding, [*Approximate Bayesian computation in population genetics*](https://doi.org/10.1093/genetics/162.4.2025), *Genetics* **162** (2002), p. 2026, rejection step (7), and p. 2027, the local-constant indicator-kernel specialization in equation (8).
