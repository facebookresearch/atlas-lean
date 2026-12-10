# Multivariate Tweedie formula for general priors

For any Borel prior $X \sim q_0$ on $\mathbb{R}^d$ with finite first moment and Gaussian noise $\tilde{X} = X + \sigma Z$, the posterior mean $\mathbb{E}[X \mid \tilde{X} = y]$ equals $y + \sigma^2 \nabla \log q_\sigma(y)$ everywhere.

Let $d \ge 1$ be an integer, let $\sigma > 0$, let $X \sim q_0$ be any Borel probability measure on $\mathbb{R}^d$ with finite first moment $\mathbb{E}[\|X\|_2] < \infty$ (not required to admit a density or have finite support), and let $\tilde{X} = X + \sigma Z$ with $Z \sim \mathcal{N}(0, I_d)$ independent of $X$.

Let $q_\sigma : \mathbb{R}^d \to (0, \infty)$ denote the strictly positive $C^\infty$ Lebesgue density of $\tilde{X}$:

$$
q_\sigma(y) = \int_{\mathbb{R}^d} (2 \pi \sigma^2)^{-d/2} \exp\!\left(-\frac{\|y - x\|_2^2}{2 \sigma^2}\right) dq_0(x).
$$

Then for every $y \in \mathbb{R}^d$, the Bayes posterior expectation of $X$ given $\tilde{X} = y$ is uniquely represented in terms of the marginal score $\nabla \log q_\sigma(y)$ by the **multivariate Tweedie (Robbins–Miyasawa–Brown) identity**:

$$
\mathbb{E}[X \mid \tilde{X} = y] = y + \sigma^2 \nabla \log q_\sigma(y).
$$

More generally, for $\Sigma \succ 0$ and $Z \sim \mathcal{N}(0, \Sigma)$, the added noise $\sigma Z$ has covariance $\sigma^2 \Sigma$, and the posterior mean equals $y + \sigma^2 \Sigma \nabla \log q_{\sigma^2 \Sigma}(y)$, where $q_{\sigma^2 \Sigma}$ is the density of $X + \sigma Z$ (Raphan and Simoncelli, §6.1, Table 1). The proof differentiates $q_\sigma(y)$ under the integral sign using the Gaussian kernel decay bound $\|(y - x) \exp(-\|y - x\|_2^2 / (2\sigma^2))\|_2$ and Bayes' formula for the posterior measure $q_0(dx \mid \tilde{X} = y)$.

## Depends on

- [Score of a density](../sampling-guarantees-for-score-based-diffusion-mo/log-density-score.md)

## Proof depends on

- [Score of a density](../sampling-guarantees-for-score-based-diffusion-mo/log-density-score.md)

## Background

- [Score and optimal denoiser for Gaussian data](../gaussian-data-score-and-denoiser.md): Gaussian-prior score and denoiser specialization
- [Tweedie's formula](../../../../Probability/bayesian-statistics/empirical-bayes-and-tweedie-s-formula/gaussian-posterior-mean-eq-add-mul-deriv.md): one-dimensional Gaussian Tweedie formula
- [Finite-support Tweedie score identity](../../bayesian-inference-and-sampling/mixture-models/has-gradient-at-log-marginal-joint-of-me.md): finite-support multivariate Tweedie specialization

## Sources

- L. D. Brown, *Admissible estimators, recurrent diffusions, and insoluble boundary value problems*, The Annals of Mathematical Statistics 42(3) (1971), 855–903, Section 2 (Bayes estimator identity $\delta(x) = x + \nabla \log f^*(x)$ for arbitrary Borel priors). <https://doi.org/10.1214/aoms/1177693318>
- M. Raphan and E. P. Simoncelli, *Least squares estimation without priors or supervision*, Neural Computation 23(2) (2011), 374–420, Section 2 (general-prior multivariate empirical Bayes / Miyasawa–Tweedie identity). <https://doi.org/10.1162/NECO_a_00076>
- B. Efron, *Tweedie's formula and selection bias*, Journal of the American Statistical Association 106(496) (2011), 1602–1614, Section 2. <https://doi.org/10.1198/jasa.2011.tm11181>
