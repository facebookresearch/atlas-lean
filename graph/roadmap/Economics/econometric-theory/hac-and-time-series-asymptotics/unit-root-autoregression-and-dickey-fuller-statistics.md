# Unit-root autoregression and Dickey–Fuller statistics

**Unit-root autoregression.** Given real innovations $u_1, \dots, u_n$, the first-order autoregression with a unit root is

$$
y_t = y_{t-1} + u_t, \qquad t = 1, \dots, n, \qquad y_0 = 0,
$$

so that $y_t = \sum_{s=1}^{t} u_s$ is the partial sum of the innovations.

**Least-squares statistics.** The least-squares estimator from the regression of $y_t$ on $y_{t-1}$ without intercept, its residuals and residual variance, and its $t$-statistic for the hypothesis $\rho = 1$ are

$$
\hat\rho = \frac{\sum_{t=1}^{n} y_{t-1} y_t}{\sum_{t=1}^{n} y_{t-1}^2}, \qquad \hat u_t = y_t - \hat\rho\, y_{t-1}, \qquad s^2 = \frac{1}{n}\sum_{t=1}^{n}\hat u_t^2, \qquad t_{\hat\rho} = \frac{\hat\rho - 1}{s\left(\sum_{t=1}^{n} y_{t-1}^2\right)^{-1/2}},
$$

defined when $\sum_{t=1}^{n} y_{t-1}^2 \gt 0$ and $s \gt 0$. The **Dickey–Fuller coefficient statistic** is $n(\hat\rho - 1)$ and the **Dickey–Fuller $t$-statistic** is $t_{\hat\rho}$.

## Depends on

None.

## Sources

- David A. Dickey and Wayne A. Fuller, "Distribution of the Estimators for Autoregressive Time Series with a Unit Root", *Journal of the American Statistical Association* 74(366a):427–431, 1979, [doi:10.1080/01621459.1979.10482531](https://doi.org/10.1080/01621459.1979.10482531).
- P. C. B. Phillips, "Time Series Regression with a Unit Root", *Econometrica* 55(2):277–301, 1987, [doi:10.2307/1913237](https://doi.org/10.2307/1913237).
