# Zero-covariance approximation for Q_x1 and Q_x2

This page concerns what to do in two-sample multivariable Mendelian randomization when summary data do not report the covariance between a variant's estimated effects on the two exposures, which the under-identification statistics need.

Consider multivariable MR with two exposures $X_1, X_2$ and $L$ independent variants. From summary data take SNP–exposure estimates $\hat\pi_{1j}, \hat\pi_{2j}$ of the effect of variant $j$ on $X_1, X_2$, with variances $\sigma_{1j}^2, \sigma_{2j}^2$ and covariance $\sigma_{12j}$. The covariance $\sigma_{12j}$ can only be calculated from individual participant data.

The modified Cochran statistic for $X_1$ is

$$Q_{x1} = \sum_{j=1}^{L}\frac{(\hat\pi_{1j} - \hat\delta\,\hat\pi_{2j})^2}{\sigma_{x1j}^2}, \qquad \sigma_{x1j}^2 = \sigma_{1j}^2 + \hat\delta^2\sigma_{2j}^2 - 2\hat\delta\,\sigma_{12j},$$

with $\hat\delta$ an efficient estimate of the scalar $\delta$ in $\hat\pi_{1j} = \delta\hat\pi_{2j} + v_j$, where $v_j$ is an error term. $Q_{x2}$ is the same statistic with the roles of $\hat\pi_{1j}$ and $\hat\pi_{2j}$ swapped.

**Proposition.** If $\sigma_{12j}$ is unavailable it can be set to zero, which is exact when the two exposures come from separate samples and a good approximation when $\hat\delta\sigma_{12j}$ is small.

## Sources

- E. Sanderson, G. Davey Smith, F. Windmeijer and J. Bowden, "An examination of multivariable Mendelian randomization in the single-sample and two-sample summary data settings", *International Journal of Epidemiology* 48(3) (2019), 713–727, <https://doi.org/10.1093/ije/dyy262> (PMC6734942), section "Approximating $Q_{x1}$, $Q_{x2}$ and $Q_A$ with incomplete information".
