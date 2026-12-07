# Russian-roulette unbiased estimation of reciprocal normalizing constants

Combining a geometric-series (Russian roulette) randomized truncation with unbiased MCMC or importance-sampling estimates of $Z(\theta)$ yields finite-time unbiased estimators of the reciprocal normalizing constant $1/Z(\theta)$ and log-normalizing ratios.

Let $Z > 0$ be an unknown normalizing constant, and suppose we can generate independent unbiased estimators $\widehat{Z}_1, \widehat{Z}_2, \dots$ of $Z$ satisfying $\mathbb{E}[\widehat{Z}_j] = Z$ together with a known scale constant $M > Z / 2$ (typically $M \ge Z$, so $0 < Z < 2M$) such that $\mathbb{E}[|1 - \widehat{Z}_1 / M|] < 1$. Writing

$$
\frac{1}{Z} = \frac{1}{M} \sum_{n=0}^\infty \left(1 - \frac{Z}{M}\right)^n
$$

and letting $N$ be an independent $\mathbb{N}$-valued random truncation time with $\mathbb{P}(N \ge n) > 0$ for all $n \ge 0$, the **Russian-roulette reciprocal normalizing-constant estimator**

$$
\widehat{Z^{-1}} := \frac{1}{M} \sum_{n=0}^{N} \frac{\prod_{j=1}^n (1 - \widehat{Z}_j / M)}{\mathbb{P}(N \ge n)}
$$

(with empty product $1$ at $n = 0$) satisfies $\mathbb{E}[\widehat{Z^{-1}}] = 1/Z$ because $\sum_{n=0}^\infty (\mathbb{E}[|1 - \widehat{Z}_1 / M|])^n < \infty$. Paired with coupled unbiased MCMC estimators of thermodynamic-integration derivatives $\partial_t \log Z(t) = \mathbb{E}_{\pi_t}[\partial_t \log \tilde\pi_t(X)]$ over a randomized quadrature point $T \sim \mathrm{Unif}[0, 1]$, this yields unbiased estimators of both $1/Z$ and $\log(Z_1 / Z_0)$.

## Depends on

- [Unbiasedness and finite variance of the Glynn–Rhee estimator](../glynn-rhee-and-coupled-telescoping/glynn-rhee-unbiasedness-and-finite-variance.md)
- [Unbiased gradient estimation for intractable normalizing constants](unbiased-gradient-estimation-for-energy-based-models.md)
- [Sequential Monte Carlo samplers give unbiased normalizing-constant estimates](../../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/monte-carlo-and-importance-sampling/smc-sampler-unbiasedness-of-the-normalizing-cons.md)
- [Exact posterior marginal of a pseudo-marginal Metropolis–Hastings chain](../../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/monte-carlo-and-importance-sampling/pseudo-marginal-mh-exactness-with-unbiased-nonne.md)

## Proof depends on

- [Unbiasedness and finite variance of the Glynn–Rhee estimator](../glynn-rhee-and-coupled-telescoping/glynn-rhee-unbiasedness-and-finite-variance.md)
- [Unbiased gradient estimation for intractable normalizing constants](unbiased-gradient-estimation-for-energy-based-models.md)
- [Sequential Monte Carlo samplers give unbiased normalizing-constant estimates](../../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/monte-carlo-and-importance-sampling/smc-sampler-unbiasedness-of-the-normalizing-cons.md)

## Expansion

Decompose into: (a) absolute-summability and Fubini justification for the randomized Neumann/geometric series $\widehat{Z^{-1}}$; (b) explicit finite-variance condition on the truncation survival probabilities $\mathbb{P}(N \ge n)$ relative to $\mathbb{E}[(1 - \widehat{Z}_1/M)^2]$; (c) sign-reweighted pseudo-marginal MCMC validity when $\widehat{Z^{-1}}$ can take negative values; and (d) thermodynamic-integration unbiasedness for $\log(Z_1 / Z_0)$ via coupled unbiased MCMC.

## Sources

- A.-M. Lyne, M. Girolami, Y. Atchadé, H. Strathmann, and D. Simpson, *On Russian roulette estimates for Bayesian inference with doubly-intractable likelihoods*, Statistical Science 30(4) (2015), 443–467, §3–§4, [DOI:10.1214/15-STS523](https://doi.org/10.1214/15-STS523).
- L. Middleton, G. Deligiannidis, A. Doucet, and P. E. Jacob, *Unbiased Markov chain Monte Carlo for intractable target distributions*, Electronic Journal of Statistics 14(2) (2020), 2842–2891, §2 and §4, [DOI:10.1214/20-EJS1727](https://doi.org/10.1214/20-EJS1727).
