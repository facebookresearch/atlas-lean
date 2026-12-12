# Arellano-Bond difference GMM for dynamic panels

Arellano and Bond showed that first-differencing the dynamic panel AR(1) model and using all available lagged levels as instruments yields a consistent, asymptotically normal and efficient GMM estimator for short panels, together with overidentification and serial-correlation tests.

**Setting.** The dynamic panel AR(1) model with fixed effects, $T\ge 3$ fixed, $N\to\infty$, finite fourth moments. Let $Z_i$ be block diagonal with row $t$ equal to $(y_{i0},\dots,y_{i,t-2})$ for $t=2,\dots,T$, so there are $L=T(T-1)/2$ moments $g_i(\rho)=Z_i'(\Delta y_i-\rho\Delta y_{i,-1})$. Assume relevance: $D=\mathbb{E}[Z_i'\Delta y_{i,-1}]\neq 0$, and $S=\mathbb{E}[Z_i'\Delta u_i\Delta u_i'Z_i]$ positive definite.

**Theorem (Arellano and Bond 1991).** The moments $\mathbb{E}[g_i(\rho)]=0$ hold and identify $\rho$. The two-step GMM estimator with weight matrix $\big(N^{-1}\sum_iZ_i'\Delta\hat u_i\Delta\hat u_i'Z_i\big)^{-1}$ satisfies

$$
\sqrt N(\hat\rho-\rho)\xrightarrow{d}\mathcal N\big(0,(D'S^{-1}D)^{-1}\big),
$$

and is efficient among GMM estimators based on these moments. The Hansen-Sargan statistic converges to $\chi^2_{L-1}$. For $T\ge 4$, the statistic $m_2$ for second-order serial correlation of differenced residuals converges to $\mathcal N(0,1)$ when the $u_{it}$ are serially uncorrelated, while first-order correlation of $\Delta u_{it}$ is present by construction.

## Expansion

- Verify $\mathbb{E}[y_{is}\Delta u_{it}]=0$ for $s\le t-2$ from the model assumptions.
- Apply GMM consistency and asymptotic normality with the optimal weight matrix.
- Derive the chi-square limit of the overidentification statistic.
- Derive the normal limit of $m_2$ under no serial correlation in levels.

## Depends on

- [Dynamic panel AR(1) model with fixed effects](dynamic-panel-ar1-fixed-effects.md)

## Proof depends on

- [Consistency of the generalized method of moments estimator](../../gmm-and-moment-conditions/gmm-consistency.md)
- [Asymptotic normality of the generalized method of moments estimator](../../gmm-and-moment-conditions/gmm-asymptotic-normality.md)
- [Hansen optimal GMM weighting matrix and asymptotic efficiency bound](../../gmm-and-moment-conditions/hansen-optimal-weighting-and-efficiency-bound.md)
- [Hansen's J-test of overidentifying moment restrictions](../../gmm-and-moment-conditions/hansen-j-test-of-overidentifying-restrictions.md)

## Sources

- [M. Arellano and S. Bond, Some Tests of Specification for Panel Data: Monte Carlo Evidence and an Application to Employment Equations, Review of Economic Studies 58 (1991), 277ff.](https://doi.org/10.2307/2297968)
- [D. Holtz-Eakin, W. Newey and H. S. Rosen, Estimating Vector Autoregressions with Panel Data, Econometrica 56 (1988), 1371ff.](https://doi.org/10.2307/1913103)
