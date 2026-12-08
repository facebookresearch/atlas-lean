# Delta-method variance of the NB estimate of k

This page is about the sampling variance of maximum-likelihood estimates of negative binomial dispersion. It relates the asymptotic variance of the estimate of the dispersion parameter to the asymptotic variance of the estimate of its reciprocal.

For $m > 0$ and $k > 0$ the negative binomial law $\mathrm{NB}(m, k)$ on $\{0, 1, 2, \dots\}$ is

$$\mathbb{P}(X = x) = \frac{\Gamma(k + x)}{\Gamma(k)\, x!} \left(\frac{k}{k + m}\right)^{k} \left(\frac{m}{k + m}\right)^{x}, \tag{1}$$

with mean $m$ and variance $m(1 + m/k)$.

Let $x_1, \dots, x_n$ be independent $\mathrm{NB}(m, k)$ observations, not all zero, and reparameterize by $\alpha = 1/k$. Let $\hat\alpha$ be the maximum-likelihood estimate of $\alpha$ and $\hat k = 1/\hat\alpha$. Let $\sigma^2_{\hat\alpha}$ and $\sigma^2_{\hat k}$ be the asymptotic sampling variances of $\hat\alpha$ and $\hat k$, given by the inverse of the information.

**Lemma.** By the delta method, $\sigma^2_{\hat k} \approx \sigma^2_{\hat\alpha} / \hat\alpha^4$.

## Sources

- J. O. Lloyd-Smith, "Maximum likelihood estimation of the negative binomial dispersion parameter for highly overdispersed data, with applications to infectious diseases", PLoS ONE 2(2) (2007) e180, Methods, section 2.2, <https://doi.org/10.1371/journal.pone.0000180> (PMC1791715).
