# Consistency of products of kernel estimates

This page is about piecewise ABC for a discretely observed Markov model when each one-transition factor density is estimated by a Gaussian kernel density estimate from its ABC sample. It asks how the product of these estimates behaves, as an estimator of the product of the ABC factor densities, when the ABC sample size grows.

**Setting.** Let $\theta \in \mathbb{R}^d$ have prior density $\pi(\theta)$, so that $d$ is the dimension of $\theta$. Let $x = (x_1,\dots,x_n)$, $x_i = x(t_i)$, be observations of a Markov process with transition densities $\pi(x_i \mid x_{i-1},\theta)$. For $i = 2,\dots,n$ let

$$\varphi_i(\theta) = \frac{\pi(x_i \mid x_{i-1},\theta)\,\pi(\theta)}{\int \pi(x_i \mid x_{i-1},\vartheta)\,\pi(\vartheta)\,d\vartheta},$$

the posterior given one transition started at $x_{i-1}$. For each $i$, draw $\theta^* \sim \pi$, simulate $y_i \sim \pi(\cdot \mid x_{i-1},\theta^*)$ and accept if $\|y_i - x_i\| \le \varepsilon$. The accepted draws sample an ABC approximation $\varphi_i^{\varepsilon}$ of $\varphi_i$. Repeating this gives $m$ accepted draws $\theta_i^{(1)},\dots,\theta_i^{(m)}$ for each factor, independent over $i$ and $j$, with sample covariance $Q_i$. Let $\mathcal N(\theta;\mu,\Sigma) = (2\pi)^{-d/2}|\Sigma|^{-1/2}\exp\{-\tfrac12(\theta-\mu)^\top\Sigma^{-1}(\theta-\mu)\}$ be the Gaussian density. The Gaussian kernel density estimate of factor $i$ with bandwidth matrix $H_i$ is

$$\hat\varphi_i(\theta) = \frac{1}{m}\sum_{j=1}^m \mathcal N\big(\theta;\theta_i^{(j)},H_i\big).$$

For an estimator $\hat f$ of a density $f$, with $E$ the expectation over the ABC samples, the bias is $E\hat f(\theta) - f(\theta)$, the variance is $E\big[(\hat f(\theta) - E\hat f(\theta))^2\big]$, and the mean integrated squared error is $E\int (\hat f(\theta) - f(\theta))^2\,d\theta$. A quantity is $o(1)$ as $m \to \infty$ when it tends to zero as $m \to \infty$.

**Theorem.** If each factor is estimated by the Gaussian kernel density estimate $\hat\varphi_i$ from its $m$ accepted draws, with bandwidth matrix $H_i = q\,m^{-2/(d+4)}Q_i$ ($q > 0$ fixed, $d$ the dimension of $\theta$), then, under the regularity conditions of Wand and Jones (1995) on each $\varphi_i^{\varepsilon}$, the bias, variance and mean integrated squared error of $\prod_i\hat\varphi_i$ as an estimator of $\prod_i\varphi_i^{\varepsilon}$ are $o(1)$ as $m \to \infty$ with $n$ fixed.

## Sources

- S. R. White, T. Kypraios, S. P. Preston, "Piecewise Approximate Bayesian Computation: fast inference for discretely observed Markov models using a factorised posterior distribution", Statistics and Computing (2015), Section 2.2, Eqs. (12)–(16), <https://doi.org/10.1007/s11222-013-9432-2>, PMCID PMC4470364.
