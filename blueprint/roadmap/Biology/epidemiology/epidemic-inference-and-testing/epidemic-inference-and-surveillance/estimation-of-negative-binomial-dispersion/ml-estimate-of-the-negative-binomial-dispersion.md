# ML estimate of the negative binomial dispersion

This page is about the maximum-likelihood estimate of the dispersion parameter of a negative binomial law from independent counts. It works with the reciprocal of the dispersion parameter, and it says which value is assigned when the likelihood is largest at the Poisson boundary.

For $m > 0$ and $k > 0$ the negative binomial law $\mathrm{NB}(m, k)$ on $\{0, 1, 2, \dots\}$ is

$$\mathbb{P}(X = x) = \frac{\Gamma(k + x)}{\Gamma(k)\, x!} \left(\frac{k}{k + m}\right)^{k} \left(\frac{m}{k + m}\right)^{x}, \tag{1}$$

with mean $m$ and variance $m(1 + m/k)$. The Poisson law with mean $m$ is the limit $k \to \infty$.

Let $x_1, \dots, x_n$ ($n \ge 2$) be independent $\mathrm{NB}(m, k)$ observations, not all zero, and reparameterize by $\alpha = 1/k$. Let $\bar x = \frac{1}{n} \sum_{i=1}^{n} x_i$ be the sample mean, so $\bar x > 0$, and let $s^2 = \frac{1}{n-1} \sum_{i=1}^{n} (x_i - \bar x)^2$ be the sample variance. A sample is underdispersed when $s^2 < \bar x$. For $\alpha > 0$ the log-likelihood is $\ell(m, \alpha) = \sum_{i=1}^{n} \log \mathbb{P}(X = x_i)$, with $\mathbb{P}$ given by (1) and $k = 1/\alpha$. At $\alpha = 0$ it is extended by its Poisson limit $\ell(m, 0) = \sum_{i=1}^{n} (x_i \log m - m - \log x_i!)$. With $m = \bar x$, $\ell(\bar x, \alpha)$ is continuous in $\alpha \ge 0$ and tends to $-\infty$ as $\alpha \to \infty$, because some $x_i > 0$. So its supremum over $\alpha > 0$ is either attained at some $\alpha > 0$ or approached only as $\alpha \to 0$.

**Definition.** $\hat\alpha$ maximizes the log-likelihood in $\alpha$ with $m = \bar x$, numerically, over $\alpha > 0$, and $\hat k = 1/\hat\alpha$; when the supremum over $\alpha > 0$ is approached only as $\alpha \to 0$, which includes underdispersed samples (sample variance below the mean), the sample is assigned the boundary $\hat\alpha \to 0$, i.e. $\hat k \to \infty$.

Working with $\alpha$ removes the discontinuity at homogeneous data ($\alpha \to 0$ instead of $k \to \infty$), extends continuously to underdispersion ($\alpha < 0$), and gives a more symmetric sampling distribution than $k$.

## Expansion

Simulation over $m \in \{0.5, 1, 3\}$, $k \in \{0.1, \dots, 10\}$ and $n \in \{10, 30, 100, 300\}$ shows that $\hat k$ is biased upward in small samples (small samples rarely contain values from the long right tail, so they look more homogeneous), with bias decreasing in $n$ and $m$. For $k \le 1$, $n \ge 100$ gives accurate estimates and $n = 10$ is unreliable. Since none of the mechanisms studied biases $\hat k$ downward, overestimating the degree of overdispersion is rare. Pooling heterogeneous groups is the exception: it lowers the dispersion estimate.

## Sources

- J. O. Lloyd-Smith, "Maximum likelihood estimation of the negative binomial dispersion parameter for highly overdispersed data, with applications to infectious diseases", PLoS ONE 2(2) (2007) e180, Methods, section 2.2, <https://doi.org/10.1371/journal.pone.0000180> (PMC1791715).
