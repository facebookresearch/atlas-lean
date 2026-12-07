# ML estimate of the negative binomial mean

This page is about maximum-likelihood estimation of the mean of a negative binomial law from independent counts. It answers the question: when the dispersion parameter is held fixed, which value of the mean maximizes the likelihood?

For $m > 0$ and $k > 0$ the negative binomial law $\mathrm{NB}(m, k)$ on $\{0, 1, 2, \dots\}$ is

$$\mathbb{P}(X = x) = \frac{\Gamma(k + x)}{\Gamma(k)\, x!} \left(\frac{k}{k + m}\right)^{k} \left(\frac{m}{k + m}\right)^{x}, \tag{1}$$

with mean $m$ and variance $m(1 + m/k)$.

Let $x_1, \dots, x_n$ be independent $\mathrm{NB}(m, k)$ observations, not all zero. Their sample mean is $\bar x = \frac{1}{n} \sum_{i=1}^{n} x_i$. The likelihood is $L(m, k) = \prod_{i=1}^{n} \mathbb{P}(X = x_i)$, with $\mathbb{P}$ given by (1). The score in $m$ is the derivative of $\log L(m, k)$ with respect to $m$.

**Theorem.** For every fixed $k > 0$ the likelihood is maximized in $m$ at the sample mean $\hat m = \bar x$. Indeed, the score in $m$ is

$$\sum_{i=1}^{n} \left(\frac{x_i}{m} - \frac{x_i + k}{m + k}\right) = \frac{k}{m(m + k)} \sum_{i=1}^{n} x_i - \frac{n k}{m + k},$$

which vanishes exactly at $m = \bar x$.

## Sources

- J. O. Lloyd-Smith, "Maximum likelihood estimation of the negative binomial dispersion parameter for highly overdispersed data, with applications to infectious diseases", PLoS ONE 2(2) (2007) e180, Methods, section 2.2, <https://doi.org/10.1371/journal.pone.0000180> (PMC1791715).
