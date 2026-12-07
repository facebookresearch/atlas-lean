# Method-of-moments estimator of the NB dispersion

This page is about estimating the dispersion parameter of a negative binomial law by matching moments. It uses the sample mean and the sample variance of independent counts in place of the likelihood.

For $m > 0$ and $k > 0$ the negative binomial law $\mathrm{NB}(m, k)$ on $\{0, 1, 2, \dots\}$ is

$$\mathbb{P}(X = x) = \frac{\Gamma(k + x)}{\Gamma(k)\, x!} \left(\frac{k}{k + m}\right)^{k} \left(\frac{m}{k + m}\right)^{x}, \tag{1}$$

with mean $m$ and variance $m(1 + m/k)$.

Let $x_1, \dots, x_n$ be independent $\mathrm{NB}(m, k)$ observations, with sample mean $\bar x = \frac{1}{n} \sum_{i=1}^{n} x_i$.

**Definition.** The method-of-moments estimator is $\hat k_{\mathrm{mom}} = \bar x^2 / (s^2 - \bar x)$, with $s^2$ the sample variance.

## Sources

- J. O. Lloyd-Smith, "Maximum likelihood estimation of the negative binomial dispersion parameter for highly overdispersed data, with applications to infectious diseases", PLoS ONE 2(2) (2007) e180, Discussion, <https://doi.org/10.1371/journal.pone.0000180> (PMC1791715).
