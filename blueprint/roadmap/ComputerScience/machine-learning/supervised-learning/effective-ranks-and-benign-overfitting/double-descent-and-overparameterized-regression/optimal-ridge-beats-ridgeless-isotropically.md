# Optimal ridge regularization eliminates the isotropic double-descent peak

In isotropic proportional linear regression with signal-to-noise ratio $\mathrm{SNR} = r^2 / \sigma^2 > 0$, optimal ridge penalty $\lambda^* = \gamma / \mathrm{SNR}$ strictly dominates ridgeless interpolation and remains finite at $\gamma = 1$.

In the proportional isotropic linear model ($p / n \to \gamma \in (0, \infty)$, $\Sigma = I_p$, $\|\beta^*\|_2^2 = r^2 > 0$, noise variance $\sigma^2 > 0$, signal-to-noise ratio $\mathrm{SNR} = r^2 / \sigma^2 > 0$), consider the ridge estimator

$$
\hat{\beta}_\lambda = \bigl(X^\top X + n \lambda I_p\bigr)^{-1} X^\top y, \qquad \lambda > 0.
$$

Let $m_S(-\lambda)$ be the Stieltjes transform of the Marchenko–Pastur distribution of $\frac{1}{n} X^\top X$ evaluated at $-\lambda < 0$, which is the unique positive root of $\gamma \lambda m^2 + (1 - \gamma + \lambda) m - 1 = 0$:

$$
m_S(-\lambda) = \frac{-(1 - \gamma + \lambda) + \sqrt{(1 - \gamma + \lambda)^2 + 4 \gamma \lambda}}{2 \gamma \lambda}.
$$

1. **Optimal penalty.** The asymptotic out-of-sample excess risk

    $$
    R_{\mathrm{ridge}}(\gamma; \lambda) = \sigma^2 \gamma m_S(-\lambda) + (r^2 \lambda^2 - \sigma^2 \gamma \lambda) m_S'(-\lambda)
    $$

    is uniquely minimized over $\lambda \in (0, \infty)$ at

    $$
    \lambda^* = \frac{\gamma}{\mathrm{SNR}} = \frac{\gamma \sigma^2}{r^2} > 0.
    $$

2. **Exact optimal risk and absence of peak.** Substituting $\lambda^*$ annihilates the derivative term and yields

    $$
    R_{\mathrm{ridge}}(\gamma; \lambda^*) = \sigma^2 \gamma m_S(-\lambda^*) = \frac{r^2}{2 \gamma} \left( \sqrt{(1 - \gamma + \lambda^*)^2 + 4 \gamma \lambda^*} - (1 - \gamma + \lambda^*) \right).
    $$

    This optimal ridge risk remains finite at the interpolation threshold $\gamma = 1$ and strictly improves upon the ridgeless limit for every $\gamma \in (0, \infty) \setminus \{1\}$.

## Depends on

- [Ridge estimate](../../least-squares-ridge-and-lasso-regression/ridge-estimate.md)
- [Proportional-asymptotic double descent for isotropic ridgeless regression](asymptotic-double-descent-isotropic-linear.md)

## Proof depends on

- [Ridge estimate](../../least-squares-ridge-and-lasso-regression/ridge-estimate.md)
- [Closed form of ridge regression](../../least-squares-ridge-and-lasso-regression/ridge-le-ridge-estimate.md)
- [Proportional-asymptotic double descent for isotropic ridgeless regression](asymptotic-double-descent-isotropic-linear.md)

## Sources

- T. Hastie, A. Montanari, S. Rosset, and R. J. Tibshirani, *Surprises in high-dimensional ridgeless least squares interpolation*, The Annals of Statistics 50(2) (2022), 949–986, Section 6.1 and Corollary 6. <https://doi.org/10.1214/21-AOS2133>
