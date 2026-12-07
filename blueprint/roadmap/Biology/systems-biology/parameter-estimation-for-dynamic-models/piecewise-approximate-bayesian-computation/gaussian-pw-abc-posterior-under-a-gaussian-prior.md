# Gaussian PW-ABC posterior under a Gaussian prior

This page is about the piecewise ABC estimate of the posterior of a discretely observed Markov model when each one-transition factor is approximated by a Gaussian density. It asks what this posterior estimate is when the prior is also Gaussian.

**Setting.** Let $\theta \in \mathbb{R}^d$ have prior density $\pi(\theta)$ and let $x = (x_1,\dots,x_n)$, $x_i = x(t_i)$, be observations of a Markov process with transition densities $\pi(x_i \mid x_{i-1},\theta)$. For $i = 2,\dots,n$ let

$$\varphi_i(\theta) = \frac{\pi(x_i \mid x_{i-1},\theta)\,\pi(\theta)}{\int \pi(x_i \mid x_{i-1},\vartheta)\,\pi(\vartheta)\,d\vartheta},$$

the posterior given one transition started at $x_{i-1}$. For each $i$, draw $\theta^* \sim \pi$, simulate $y_i \sim \pi(\cdot \mid x_{i-1},\theta^*)$ and accept if $\|y_i - x_i\| \le \varepsilon$. The accepted draws sample an ABC approximation $\varphi_i^{\varepsilon}$ of $\varphi_i$. Let $\hat\mu_i$ and $Q_i$ be the sample mean and sample covariance of the $m$ accepted draws for factor $i$, and let $\mathcal N(\mu,\Sigma)$ denote the $d$-dimensional Gaussian density with mean $\mu$ and covariance $\Sigma$. Each factor is approximated by $\mathcal N(\hat\mu_i, Q_i)$. The PW-ABC posterior is the product of these approximations over $i = 2,\dots,n$, multiplied by $\pi(\theta)^{2-n}$ and normalised. Let

$$B^{-1} = \sum_{i=2}^n Q_i^{-1}, \qquad a = B\sum_{i=2}^n Q_i^{-1}\hat\mu_i.$$

The prior $\mathcal N(\mu_{pri}, \Sigma_{pri})$ has mean $\mu_{pri}$ and covariance $\Sigma_{pri}$. The precision of a Gaussian is the inverse of its covariance matrix.

**Proposition.** With a Gaussian prior $\mathcal N(\mu_{pri}, \Sigma_{pri})$ the PW-ABC posterior is Gaussian with precision $B^{-1} - (n-2)\Sigma_{pri}^{-1}$ and mean $\big(B^{-1} - (n-2)\Sigma_{pri}^{-1}\big)^{-1}\big(B^{-1}a - (n-2)\Sigma_{pri}^{-1}\mu_{pri}\big)$, provided that precision matrix is positive definite.

## Expansion

The Gaussian formulas follow from adding precisions and precision-weighted means of Gaussian densities; the prior appears with exponent $2-n$, hence the subtracted term.

## Sources

- S. R. White, T. Kypraios, S. P. Preston, "Piecewise Approximate Bayesian Computation: fast inference for discretely observed Markov models using a factorised posterior distribution", Statistics and Computing (2015), Section 2.3, Eqs. (19)–(21), <https://doi.org/10.1007/s11222-013-9432-2>, PMCID PMC4470364.
