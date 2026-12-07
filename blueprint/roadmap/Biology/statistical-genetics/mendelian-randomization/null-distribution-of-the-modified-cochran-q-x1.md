# Null distribution of the modified Cochran Q_x1

This page concerns how to test, from two-sample summary data, whether genetic variants can identify the effect of each of two exposures in multivariable Mendelian randomization. The test uses a modified Cochran heterogeneity statistic built from the SNP–exposure estimates.

Consider multivariable MR with two exposures $X_1, X_2$, an outcome, and $L$ independent variants. Let $\pi_{1j}, \pi_{2j}$ be the true effects of variant $j$ on $X_1$ and $X_2$. From summary data take SNP–exposure estimates $\hat\pi_{1j}, \hat\pi_{2j}$ with variances $\sigma_{1j}^2, \sigma_{2j}^2$ and covariance $\sigma_{12j}$.

The two-sample MVMR model fits $\hat\Gamma_j = \beta_1\hat\pi_{1j} + \beta_2\hat\pi_{2j} + \epsilon_j$. Here $\hat\Gamma_j$ is the estimated SNP–outcome association, $\beta_1, \beta_2$ are the causal effects of $X_1, X_2$ on the outcome, and $\epsilon_j$ is an error term.

Separate strong $F$-statistics for $X_1$ and $X_2$ are necessary but not sufficient. The instruments must predict $X_1$ conditionally on their prediction of $X_2$. This fails if $(\pi_{1j})_j$ is proportional to $(\pi_{2j})_j$, and then the model is under-identified.

Test under-identification for $X_1$ with the modified Cochran statistic

$$Q_{x1} = \sum_{j=1}^{L}\frac{(\hat\pi_{1j} - \hat\delta\,\hat\pi_{2j})^2}{\sigma_{x1j}^2}, \qquad \sigma_{x1j}^2 = \sigma_{1j}^2 + \hat\delta^2\sigma_{2j}^2 - 2\hat\delta\,\sigma_{12j}.$$

Here $\hat\delta$ is an efficient estimate of the scalar $\delta$ in $\hat\pi_{1j} = \delta\hat\pi_{2j} + v_j$, and $v_j$ is an error term. $\chi^2_{L-1}$ is the chi-squared distribution with $L-1$ degrees of freedom.

**Theorem.** Let $\hat\delta$ be an efficient estimate of $\delta$. Under the null that the instruments cannot predict both exposures, that is $\pi_{1j} = \delta\pi_{2j}$ for all $j$ (exact proportionality), $Q_{x1}$ is asymptotically $\chi^2_{L-1}$.

Rejection ("heterogeneity is good") indicates that $X_1$ is identified. Swapping the roles of the exposures gives $Q_{x2}$, and both must exceed the critical value. If $\sigma_{12j}$ is unavailable it can be set to zero. This is exact when the two exposures come from separate samples, and a good approximation when $\hat\delta\sigma_{12j}$ is small.

## Expansion

If $\pi_1 = \delta\pi_2$ exactly, the genetic predictions of $X_1$ and $X_2$ are collinear, and $(\beta_1, \beta_2)$ is not identified. Then $\hat\pi_{1j} - \delta\hat\pi_{2j}$ is pure estimation noise with variance $\sigma_{x1j}^2$. So $Q_{x1}$ is a sum of $L$ squared standardized normals with one fitted parameter, hence $\chi^2_{L-1}$. Any real departure from proportionality adds a noncentral term and inflates $Q_{x1}$. In the summary-data setting $Q_{x1}$ thus plays the role of the over-identification test of the individual-level construction.

## Sources

- E. Sanderson, G. Davey Smith, F. Windmeijer and J. Bowden, "An examination of multivariable Mendelian randomization in the single-sample and two-sample summary data settings", *International Journal of Epidemiology* 48(3) (2019), 713–727, <https://doi.org/10.1093/ije/dyy262> (PMC6734942), section "The two-sample summary data setting", subsection "Assessing instrument strength: heterogeneity is 'good'", Equation (12) and the paragraph after it (Table 2).
