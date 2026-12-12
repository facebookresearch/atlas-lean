# Fu's best linear unbiased estimator of theta from the site frequency spectrum

Among linear unbiased estimators of $\theta$ built from the site frequency spectrum, the generalised least squares estimator with Fu's coalescent covariance has the smallest variance, no larger than Watterson's or Tajima's.

Let $n \ge 2$ and let $\xi = (\xi_1,\dots,\xi_{n-1})$ be the unfolded site frequency spectrum of a sample of $n$ sequences under the neutral constant-size coalescent with infinite-sites mutation, so that $\mathbb E[\xi_i] = \theta/i$ and $\operatorname{Cov}(\xi) = \Sigma(\theta) = \theta\operatorname{diag}(1/i) + \theta^2\sigma$, where $\sigma = (\sigma_{ij})$ is Fu's covariance matrix. Fix $\theta \gt 0$, write $a = (1/i)_{i=1}^{n-1}$, and consider estimators $w^\top\xi$ with $w^\top a = 1$.

**Theorem (Fu, 1994).** The unique minimiser of $\operatorname{Var}(w^\top\xi)$ over linear unbiased estimators is $w^\ast = \Sigma(\theta)^{-1}a/(a^\top\Sigma(\theta)^{-1}a)$, with minimum variance

$$
\operatorname{Var}\bigl({w^\ast}^\top\xi\bigr) = \frac{1}{a^\top\Sigma(\theta)^{-1}a} \le \min\bigl\{\operatorname{Var}(\hat\theta_W),\ \operatorname{Var}(\hat\theta_\pi)\bigr\},
$$

where $\hat\theta_W$ and $\hat\theta_\pi$ are Watterson's and Tajima's estimators. Because $\Sigma$ depends on $\theta$, the practical estimator is obtained by iterating this weighting from an initial estimate.

## Depends on

- [Expected site frequency spectrum](../expected-site-frequency-spectrum/integral-sfs.md)
- [Fu's covariance matrix $\sigma_{ij}$](../fu-s-covariances-of-the-site-frequency-spectrum/fu-sigma.md)
- [Watterson's estimator is unbiased](../../kingman-s-coalescent-and-watterson-s-estimator/watterson-unbiased.md)

## Proof depends on

- [Gauss–Markov covariance minimality](../../../../Probability/linear-models-multivariate/gauss-markov-covariance-minimality.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Expectation and covariance of the site frequency spectrum under Kingman's coalescent, including Fu's $\sigma_{ij}$.
2. Generalised least squares (Gauss-Markov) characterisation of the best linear unbiased estimator for a known covariance.
3. Comparison with Watterson's and Tajima's estimators, which are particular linear unbiased estimators, and the iterative implementation.

## Sources

- [Fu, *Estimating effective population size or mutation rate using the frequencies of mutations of various classes in a sample of DNA sequences*, Genetics (1994)](https://doi.org/10.1093/genetics/138.4.1375)
