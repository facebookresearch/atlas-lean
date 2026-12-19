# Local-linear regression adjustment in approximate Bayesian computation

Beaumont, Zhang and Balding simulate pairs $(\phi_i,s_i)$: they draw a scalar parameter $\phi_i$ from the prior, then simulate a summary vector $s_i$ at that parameter value. A draw with a summary close to the observed vector $s$ gets more weight. Rather than treating $s_i$ as if it equaled $s$, the authors fit a regression near $s$ and subtract the fitted change from $s$ to $s_i$. The result estimates the posterior given the **summary**, not necessarily the posterior given the full data.

## Fitting the adjustment

The authors measure distance after scaling the summary coordinates. Their Epanechnikov kernel gives zero weight to simulations at or beyond the tolerance boundary. The local-linear fit also allows other nonnegative kernels.

- [Epanechnikov weights for simulated summaries](epanechnikov-weights.md)
- [Kernel-weighted local-linear fit](weighted-fit.md)
- [Coefficients for an invertible weighted Gram matrix](fit-coefficients.md)
- [Regression-adjusted parameter sample](adjusted-sample.md)

## Estimating the posterior mean

The fitted intercept estimates the posterior mean at $s$. Fixing the slope at zero leaves the parameters unchanged, but it does not make smooth weights uniform: the authors recover ordinary rejection sampling by using an indicator kernel as well.

- [The fitted intercept is the weighted mean of the adjusted parameters](adjusted-mean.md)
- [The local-constant indicator fit is the rejection average](rejection-average.md)

## Interpretation

Beaumont, Zhang and Balding describe the true-coefficient adjustment as exact in a linear model (p. 2027, after equation (3)). In the common-residual-law formulation, the conditional mean is affine and the residual about that mean has the same conditional distribution at every summary in the tolerance window, including the observed $s$. This is stronger than the authors’ assumptions after equation (2): uncorrelated errors with mean zero and common variance. The authors also describe departures from linearity and additivity within the window as a source of bias (p. 2027, “Choice of tolerance”).

## Background

- [Rejection ABC and the tolerance-conditioned posterior](../abc-rejection-target-law-and-zero-tolerance-disc.md)

## Sources

- M. A. Beaumont, W. Zhang and D. J. Balding, [*Approximate Bayesian computation in population genetics*](https://doi.org/10.1093/genetics/162.4.2025), *Genetics* **162** (2002), 2025–2035, pp. 2026–2027, “Regression adjustment and weighting” and “Local-linear regression.”
