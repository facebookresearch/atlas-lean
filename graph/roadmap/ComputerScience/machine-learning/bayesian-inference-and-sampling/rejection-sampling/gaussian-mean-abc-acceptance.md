# Rejection ABC acceptance probability for a Gaussian sample mean

Fix $n\ge 1$ an integer, $\theta\in\mathbb R$ and $\sigma>0$.
Under $P_\theta$ simulate independent $X_1,\ldots,X_n$ with common law
$\mathcal N(\theta,\sigma^2)$, and set $\bar X=n^{-1}\sum_{i=1}^n X_i$.
For an observed mean $s\in\mathbb R$ and tolerance $h>0$, rejection
approximate Bayesian computation (ABC) accepts the simulation when
$|\bar X-s|\le h$. Its acceptance probability at $\theta$ is

$$
P_\theta(|\bar X-s|\le h)
=\Phi\!\left(\frac{\sqrt n}{\sigma}(s+h-\theta)\right)
-\Phi\!\left(\frac{\sqrt n}{\sigma}(s-h-\theta)\right),
$$

where $\Phi$ is the cumulative distribution function of $\mathcal N(0,1)$.

## Depends on

- [Normal location family with fixed variance](../../../../Probability/statistical-estimation/likelihood-fisher-information-and-efficiency/likelihood-and-maximum-likelihood-estimators/gaussian-mean-family.md)
- [Gaussian (normal) distribution on the real line](../../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/normal-distribution-on-the-real-line/gaussian-distribution-on-the-real-line.md)
- [Standard normal CDF](../../../../Probability/central-limit-theorems/berry-esseen-theorem/kolmogorov-distance/normal-cdf.md)

## Proof depends on

- [Rejection ABC weights from a difference of distribution function values](abc-cdf-weights.md)
- [Law of the Gaussian sample mean](../../../../Probability/linear-models-multivariate/cochran-s-theorem/has-law-sample-mean.md)
- [Cdf gaussian Real eq std](../../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/continuity-of-the-gaussian-cdf/cdf-gaussian-real-eq-std.md)

## Sources

- S. A. Sisson, Y. Fan and M. A. Beaumont, *Overview of Approximate Bayesian Computation*, [arXiv:1802.09720v1](https://arxiv.org/pdf/1802.09720v1) (2018), §6.1, Example 2, pp. 24–25 (normal sample, known standard deviation and mean summary; the paragraph on Figure 5(b) uses (12) for the uniform kernel), and Example 1, (12), p. 23 (the interval probability, written here using the standard normal CDF). Published as [*Overview of ABC*](https://doi.org/10.1201/9781315117195-1), *Handbook of Approximate Bayesian Computation*, Chapman and Hall/CRC (2018), chapter 1 (not read; unverified).
