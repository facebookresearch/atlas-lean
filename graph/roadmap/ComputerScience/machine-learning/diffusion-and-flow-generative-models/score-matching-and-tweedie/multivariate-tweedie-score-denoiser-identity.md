# Multivariate Tweedie formula for general priors

Let $d \ge 1$ be an integer, $\sigma > 0$ and $q_0$ a Borel probability measure on
$\mathbb{R}^d$ with $\int \|x\|_2\,dq_0(x)<\infty$. The prior $q_0$ need not have a density
or finite support. For a real symmetric positive definite $d\times d$ matrix $\Sigma$, take
$X \sim q_0$ and $Z \sim \mathcal{N}(0,\Sigma)$ independently under their product law.
Observe $Y=X+\sigma Z$. The noise covariance is $S=\sigma^2\Sigma$.

Write $k_S(y-x)$ for the [Multivariate Gaussian density function](../../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/multivariate-normal-distribution/gaussian-density/multivariate-gaussian-pdfreal.md)
with mean $x$ and covariance $S$, evaluated at $y$. Set

$$
q_S(y)=\int_{\mathbb{R}^d} k_S(y-x)\,dq_0(x),\qquad
m_S(y)=\frac{\int_{\mathbb{R}^d} x\,k_S(y-x)\,dq_0(x)}{q_S(y)}.
$$

For every $y\in\mathbb{R}^d$, both the scalar and vector integrands are integrable with
respect to $q_0$. The function $q_S$ is a strictly positive $C^\infty$ Lebesgue density of $Y$.
The Bayes posterior mean $m_S$ satisfies $m_S(Y)=\mathbb{E}[X\mid Y]$ almost surely under the
product law. In terms of the spatial score, it satisfies the pointwise identity

$$
m_S(y)=y+\sigma^2\Sigma\nabla\log q_S(y)\qquad(y\in\mathbb{R}^d).
$$

In particular, for $\Sigma=I_d$ write $q_\sigma=q_{\sigma^2 I_d}$. Then

$$
q_\sigma(y)=\int_{\mathbb{R}^d}(2\pi\sigma^2)^{-d/2}
\exp\!\left(-\frac{\|y-x\|_2^2}{2\sigma^2}\right)dq_0(x),\qquad
m_{\sigma^2 I_d}(y)=y+\sigma^2\nabla\log q_\sigma(y).
$$

The score thus determines the Bayes ratio uniquely at every $y$. An arbitrary version of
conditional expectation need only agree with this ratio almost surely when evaluated at $Y$.

## Background

- [Score of a density](../sampling-guarantees-for-score-based-diffusion-mo/log-density-score.md): the gradient in the observation variable.
- [Score and optimal denoiser for Gaussian data](../gaussian-data-score-and-denoiser.md): Gaussian prior.
- [Tweedie's formula](../../../../Probability/bayesian-statistics/empirical-bayes-and-tweedie-s-formula/gaussian-posterior-mean-eq-add-mul-deriv.md): one dimension.
- [Finite-support Tweedie score identity](../../bayesian-inference-and-sampling/mixture-models/has-gradient-at-log-marginal-joint-of-me.md): finitely supported prior.

## Sources

- M. Raphan and E. P. Simoncelli, [*Least Squares Estimation Without Priors or Supervision*](https://www.cns.nyu.edu/pub/lcv/raphan10.pdf), Neural Computation 23(2) (2011), §2, (2.1)–(2.4) for the scalar Bayes ratio and score formula; Table 1, p. 392, and §6.1.2, (6.6) for the vector formula with Gaussian noise of general covariance.
- A. Dytso, H. V. Poor and S. Shamai (Shitz), [*Conditional Mean Estimation in Gaussian Noise: A Meta Derivative Identity With Applications*](https://par.nsf.gov/servlets/purl/10444847), IEEE Transactions on Information Theory 69(3) (2023), §I, (1)–(3) for the identity without a prior density assumption; §II, (16) and the discussion following it for positivity of the marginal density and finiteness of the posterior first moment. Identity (3) does not by itself assert the smoothness, pointwise integrability and almost-sure identification with conditional expectation stated above.
- L. D. Brown, [*Admissible Estimators, Recurrent Diffusions, and Insoluble Boundary Value Problems*](https://doi.org/10.1214/aoms/1177693318), The Annals of Mathematical Statistics 42(3) (1971), §2 on the unit-covariance identity (not read; unverified).
- B. Efron, [*Tweedie's Formula and Selection Bias*](https://efron.ckirby.su.domains/papers/2011TweediesFormula.pdf), author's manuscript (2011), §2, (2.8), p. 4 for the scalar normal case. [Journal of the American Statistical Association 106(496) (2011)](https://doi.org/10.1198/jasa.2011.tm11181), §2 (not read; unverified).
