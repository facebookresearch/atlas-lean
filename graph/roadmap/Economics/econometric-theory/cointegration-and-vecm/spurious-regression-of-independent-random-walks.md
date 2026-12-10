# Phillips spurious-regression limit for independent random walks

Regressing one independent $I(1)$ random walk on another by ordinary least squares produces a non-degenerate random limit for the slope coefficient, a non-vanishing $R^2$, and a $t$-statistic diverging at exact order $\sqrt{T}$ rather than converging to standard normal.

Let $y_t = y_{t-1} + u_t$ and $x_t = x_{t-1} + v_t$ ($t = 1, \dots, T$; $y_0 = x_0 = 0$) be independent $I(1)$ [integrated processes](integrated-processes-and-cointegration.md) whose mean-zero innovations $(u_t, v_t)$ satisfy the multivariate functional central limit theorem on $D([0, 1])^2$,

$$
T^{-1/2} \sum_{t=1}^{\lfloor T r \rfloor} \begin{pmatrix} u_t \\ v_t \end{pmatrix} \Rightarrow \begin{pmatrix} \sigma_u W_1(r) \\ \sigma_v W_2(r) \end{pmatrix},
$$

with independent standard Brownian motions $W_1, W_2$ and $\sigma_u, \sigma_v > 0$. Let $\hat{\beta}_T$, $R_T^2$, and $t_{\hat{\beta}, T}$ be the slope, coefficient of determination, and usual $t$-statistic from the OLS regression $y_t = \alpha + \beta x_t + e_t$.

**Theorem (Phillips 1986, Theorem 1).** As $T \to \infty$, letting $\widetilde{W}_j(r) = W_j(r) - \int_0^1 W_j(s)\, ds$ denote demeaned Brownian motion:

$$
\hat{\beta}_T \xrightarrow{d} \frac{\sigma_u}{\sigma_v} \frac{\int_0^1 \widetilde{W}_1(r) \widetilde{W}_2(r)\, dr}{\int_0^1 \widetilde{W}_2(r)^2\, dr},
$$

while $R_T^2$ converges in distribution to a random variable on $(0, 1)$, and $T^{-1/2} t_{\hat{\beta}, T}$ converges in distribution to an almost surely nonzero random variable so $|t_{\hat{\beta}, T}| \xrightarrow{p} \infty$. Thus standard $t$-tests spuriously reject the true null $\beta = 0$ with probability tending to $1$.

## Depends on

- [Integrated vector processes and Engle–Granger cointegration](integrated-processes-and-cointegration.md)
- [Ordinary least-squares estimator](../../../Probability/linear-models-multivariate/ordinary-least-squares/sampling-properties-of-the-ordinary-least-square/ols-estimator.md)

## Proof depends on

- [Integrated vector processes and Engle–Granger cointegration](integrated-processes-and-cointegration.md)
- [Functional CLT for martingale difference arrays in D(\[0,1\])](../../../Probability/central-limit-theorems/aldous-s-tightness-criterion-and-the-functional/tendsto-in-distribution-array-step-proce.md)

## Expansion

Decomposing Phillips's spurious-regression theorem into self-contained steps requires:

- **Continuous mapping on $D([0, 1])^2$:** proving convergence of the $T^{-2}$-scaled demeaned sample variance of $x_t$ to $\sigma_v^2 \int_0^1 \widetilde{W}_2(r)^2\, dr$ and the $T^{-2}$-scaled sample covariance of $(x_t, y_t)$ to $\sigma_u \sigma_v \int_0^1 \widetilde{W}_1 \widetilde{W}_2\, dr$ via the functional CLT and continuous mapping.
- **Residual variance scaling:** proving $T^{-1} \hat{s}_T^2 = T^{-2} \sum_{t=1}^T \hat{e}_t^2$ converges to a strictly positive random functional of $(W_1, W_2)$, giving an almost surely nonzero limit for $T^{-1/2} t_{\hat{\beta}, T}$ and hence $\mathbb{P}(|t_{\hat{\beta}, T}| > c) \to 1$ for every fixed critical value $c > 0$.

## Sources

- P. C. B. Phillips, "Understanding spurious regressions in econometrics", *Journal of Econometrics* 33(3):311–340, 1986, [doi:10.1016/0304-4076(86)90001-1](https://doi.org/10.1016/0304-4076(86)90001-1), Section 2, Theorem 1 (pp. 314–318).
