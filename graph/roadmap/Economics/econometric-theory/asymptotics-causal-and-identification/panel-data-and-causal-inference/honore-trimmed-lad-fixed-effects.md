# Honore trimmed LAD for censored panels with fixed effects

Honore showed that in censored and truncated panel regressions with fixed effects, trimming each pair of observations to a common censoring point yields residual differences symmetric about zero, giving trimmed LAD and least squares estimators that are root-n consistent for short panels.

**Setting.** Two periods (the general case uses all pairs): $y_{it}^*=x_{it}'\beta+\alpha_i+\varepsilon_{it}$, $y_{it}=\max\{0,y_{it}^*\}$, $t=1,2$; units independent and identically distributed, $N\to\infty$. Conditional on $(x_{i1},x_{i2},\alpha_i)$ the pair $(\varepsilon_{i1},\varepsilon_{i2})$ is exchangeable; the law of $\alpha_i$ is unrestricted. Let $\Delta x_i=x_{i1}-x_{i2}$ and $c_i(b)=\max\{-x_{i1}'b,-x_{i2}'b\}$.

**Theorem (Honore 1992).** Define trimmed residuals $\tilde e_{it}(b)=\max\{y_{it}-x_{it}'b,\,c_i(b)\}$. At $b=\beta$,

$$
\tilde e_{it}(\beta)=\max\{\alpha_i+\varepsilon_{it},\,c_i(\beta)\},
$$

so $(\tilde e_{i1}(\beta),\tilde e_{i2}(\beta))$ is exchangeable given $x_i$ and $\tilde e_{i1}(\beta)-\tilde e_{i2}(\beta)$ is symmetric about zero given $(x_i,\alpha_i)$ and hence given $x_i$, without requiring a model for the distribution of $\alpha_i$. Its conditional distribution can still depend on $\alpha_i$. The trimmed LAD and trimmed least squares estimators, minimizers of convex objectives built on this symmetry, are consistent and $\sqrt N$-asymptotically normal under a rank condition on $\Delta x_i$ over the region where the trimmed pair is not entirely censored. An analogous construction covers truncation.

## Expansion

- Verify the trimming identity using $c_i(\beta)\ge -x_{it}'\beta$.
- Derive conditional symmetry of the trimmed difference from exchangeability.
- Show the convex objectives are uniquely minimized at $\beta$ under the rank condition.
- Establish asymptotic normality with nonsmooth objectives by stochastic equicontinuity.

## Depends on

- [Linear unobserved-effects panel model](linear-unobserved-effects-panel-model.md)

## Proof depends on

- [Extremum estimator consistency](../extremum-gmm-and-empirical-likelihood/extremum-estimator-consistency.md)
- [Pakes-Pollard nonsmooth optimization estimators](../extremum-gmm-and-empirical-likelihood/pakes-pollard-nonsmooth-optimization.md)

## Sources

- [B. E. Honore, Trimmed LAD and Least Squares Estimation of Truncated and Censored Regression Models with Fixed Effects, Econometrica 60 (1992), 533ff.](https://doi.org/10.2307/2951583)
