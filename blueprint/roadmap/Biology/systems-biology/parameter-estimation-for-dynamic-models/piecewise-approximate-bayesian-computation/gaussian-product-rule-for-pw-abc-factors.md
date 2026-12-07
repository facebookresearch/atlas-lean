# Gaussian product rule for PW-ABC factors

This page is about piecewise ABC for a discretely observed Markov model, where each one-transition posterior factor is approximated from its own ABC sample. It asks what form the product of the factor approximations takes when each factor is approximated by a Gaussian density.

**Setting.** Let $\theta \in \mathbb{R}^d$ have prior density $\pi(\theta)$ and let $x = (x_1,\dots,x_n)$, $x_i = x(t_i)$, be observations of a Markov process with transition densities $\pi(x_i \mid x_{i-1},\theta)$. For $i = 2,\dots,n$ let

$$\varphi_i(\theta) = \frac{\pi(x_i \mid x_{i-1},\theta)\,\pi(\theta)}{\int \pi(x_i \mid x_{i-1},\vartheta)\,\pi(\vartheta)\,d\vartheta},$$

the posterior given one transition started at $x_{i-1}$. For each $i$, draw $\theta^* \sim \pi$, simulate $y_i \sim \pi(\cdot \mid x_{i-1},\theta^*)$ and accept if $\|y_i - x_i\| \le \varepsilon$. The accepted draws sample an ABC approximation $\varphi_i^{\varepsilon}$ of $\varphi_i$. The $m$ accepted draws for factor $i$ form its ABC sample, and $\hat\mu_i$ and $Q_i$ are the sample mean and sample covariance of this sample. Let $\mathcal N(\mu,\Sigma)$ denote the $d$-dimensional Gaussian density with mean $\mu$ and covariance $\Sigma$, $\mathcal N(\theta;\mu,\Sigma) = (2\pi)^{-d/2}|\Sigma|^{-1/2}\exp\{-\tfrac12(\theta-\mu)^\top\Sigma^{-1}(\theta-\mu)\}$. The product of the factor approximations is their product over $i = 2,\dots,n$, as a function of $\theta$.

**Lemma.** If each factor is approximated by $\mathcal N(\hat\mu_i, Q_i)$ (sample mean and covariance of its ABC sample), the product is proportional to $\mathcal N(a, B)$ with $B^{-1} = \sum_{i=2}^n Q_i^{-1}$ and $a = B\sum_{i=2}^n Q_i^{-1}\hat\mu_i$.

## Expansion

The Gaussian formulas follow from adding precisions and precision-weighted means of Gaussian densities. Each Gaussian factor is the Kullback–Leibler-optimal Gaussian approximation of its target, but the normalised product of these approximations need not be the best Gaussian approximation of the product.

## Sources

- S. R. White, T. Kypraios, S. P. Preston, "Piecewise Approximate Bayesian Computation: fast inference for discretely observed Markov models using a factorised posterior distribution", Statistics and Computing (2015), Section 2.1, Eqs. (7)–(11), <https://doi.org/10.1007/s11222-013-9432-2>, PMCID PMC4470364.
