# Wald confidence interval for NB dispersion

This page is about confidence intervals for the dispersion parameter of a negative binomial law. It sets out how an interval is built from the maximum-likelihood estimate of the reciprocal dispersion and its asymptotic standard error, and how that interval is carried over to the dispersion parameter itself.

For $m > 0$ and $k > 0$ the negative binomial law $\mathrm{NB}(m, k)$ on $\{0, 1, 2, \dots\}$ is

$$\mathbb{P}(X = x) = \frac{\Gamma(k + x)}{\Gamma(k)\, x!} \left(\frac{k}{k + m}\right)^{k} \left(\frac{m}{k + m}\right)^{x}, \tag{1}$$

with mean $m$ and variance $m(1 + m/k)$.

Let $x_1, \dots, x_n$ be independent $\mathrm{NB}(m, k)$ observations, not all zero, and reparameterize by $\alpha = 1/k$. Let $\bar x$ be their sample mean. Let $\hat\alpha$ be the maximum-likelihood estimate of $\alpha$, which maximizes the log-likelihood $\sum_{i=1}^{n} \log \mathbb{P}(X = x_i)$ in $\alpha$ with $m = \bar x$ over $\alpha > 0$. The information is the information matrix of this log-likelihood, and its inverse gives the asymptotic variance of the estimates. For $0 < q < 1/2$, $z_{1-q}$ is the $(1-q)$ quantile of the standard normal distribution.

**Definition.** With $\sigma_{\hat\alpha}$ the asymptotic standard error from the inverse information, the $1 - 2q$ Wald interval for $\alpha$ is $[\hat\alpha - z_{1-q}\sigma_{\hat\alpha},\ \hat\alpha + z_{1-q}\sigma_{\hat\alpha}]$; the interval for $k$ is obtained by inverting the endpoints and reversing their order, with upper limit $k = \infty$ when $\hat\alpha - z_{1-q}\sigma_{\hat\alpha} < 0$.

## Expansion

In simulations over $m \in \{0.5, 1, 3\}$, $k \in \{0.1, \dots, 10\}$ and $n \in \{10, 30, 100, 300\}$, realized coverage of nominal 90% intervals is usually below 90%, and almost all coverage failures are overestimates of $k$.

## Sources

- J. O. Lloyd-Smith, "Maximum likelihood estimation of the negative binomial dispersion parameter for highly overdispersed data, with applications to infectious diseases", PLoS ONE 2(2) (2007) e180, Methods, section 2.2, <https://doi.org/10.1371/journal.pone.0000180> (PMC1791715).
