# Moments of log GDP under a fixed network

In the setting of [log prices and GDP under a fixed network](log-prices-and-gdp-under-a-fixed-network.md), let the productivity shocks be jointly normal, $\varepsilon \sim \mathcal N(\mu, \Sigma)$ with $\Sigma$ positive definite, and keep the techniques $\alpha$ fixed, so that $y(\alpha) = \omega(\alpha)^{\top}(\varepsilon + a(\alpha))$ with $\omega(\alpha)^{\top} = \beta^{\top} L(\alpha)$.

**Theorem.** $\mathbb E[y(\alpha)] = \omega(\alpha)^{\top}(\mu + a(\alpha))$ and $\mathbb V[y(\alpha)] = \omega(\alpha)^{\top} \Sigma\, \omega(\alpha)$. Consequently, with $\omega = \omega(\alpha)$,

$$\frac{\partial\, \mathbb E[y]}{\partial \mu_i} = \omega_i, \qquad \frac{\partial\, \mathbb V[y]}{\partial \mu_i} = 0, \qquad \frac{\partial\, \mathbb E[y]}{\partial \Sigma_{ij}} = 0, \qquad \frac{\partial\, \mathbb V[y]}{\partial \Sigma_{ij}} = \omega_i \omega_j,$$

where for $i \ne j$ the derivative in $\Sigma_{ij}$ changes $\Sigma_{ij}$ and $\Sigma_{ji}$ together, keeping $\Sigma$ symmetric, and halves the result, as the source does.

**Proof.** Each $\varepsilon_i$ is normal with mean $\mu_i$, and the covariance of $\varepsilon_i$ and $\varepsilon_j$ is $\Sigma_{ij}$; in particular each $\varepsilon_i$ is square-integrable. Since $y(\alpha) = \sum_i \omega_i \varepsilon_i + \omega^{\top} a(\alpha)$, linearity of the expectation gives

$$\mathbb E[y(\alpha)] = \sum_i \omega_i \mu_i + \omega^{\top} a(\alpha).$$

Adding the constant $\omega^{\top} a(\alpha)$ does not change $y - \mathbb E y$, so by the [variance of a finite sum](../../../../Probability/moments/variances-and-covariances/variance-of-a-finite-sum/variance-sum.md) applied to $X_i = \omega_i \varepsilon_i$,

$$\mathbb V[y(\alpha)] = \sum_{i,j} \operatorname{cov}(\omega_i \varepsilon_i, \omega_j \varepsilon_j) = \sum_{i,j} \omega_i \omega_j \Sigma_{ij} = \omega^{\top} \Sigma\, \omega.$$

The mean is affine in $\mu$ with coefficient $\omega_i$ on $\mu_i$ and does not involve $\Sigma$; the variance does not involve $\mu$. In $\Sigma$, the variance has derivative $\omega_i^2$ in $\Sigma_{ii}$; for $i \ne j$, raising $\Sigma_{ij}$ and $\Sigma_{ji}$ together by $t$ raises it by $2 t\, \omega_i \omega_j$, which halved gives $\omega_i \omega_j$.

## Depends on

- [Log prices and GDP under a fixed network](log-prices-and-gdp-under-a-fixed-network.md)

## Proof depends on

- [Log prices and GDP under a fixed network](log-prices-and-gdp-under-a-fixed-network.md)
- [Variance of a finite sum](../../../../Probability/moments/variances-and-covariances/variance-of-a-finite-sum/variance-sum.md)

## Sources

- A. Kopytov, B. Mishra, K. Nimark and M. Taschereau-Dumouchel, "Endogenous production networks under supply chain uncertainty", *Econometrica* 92(5):1621–1659, 2024, <https://doi.org/10.3982/ECTA20629>: Section 3 (equation (14) and Corollary 1, with footnote 14 on derivatives in the off-diagonal entries of $\Sigma$).
