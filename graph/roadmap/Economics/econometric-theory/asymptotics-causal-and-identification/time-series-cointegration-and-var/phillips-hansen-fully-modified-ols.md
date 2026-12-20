# Phillips-Hansen fully modified OLS

In a cointegrating regression with endogenous integrated regressors and serially correlated errors, correcting OLS for endogeneity and serial correlation with long-run covariance estimates gives a mixed normal estimator and chi-square Wald tests.

**Setting.** Let $y_t=\beta^\top x_t+u_{0t}$ and $\Delta x_t=u_{xt}$ with $x_t\in\mathbb{R}^m$ not cointegrated, and $u_t=(u_{0t},u_{xt}^\top)^\top$ stationary with $T^{-1/2}\sum_{t\le\lfloor Tr\rfloor}u_t\Rightarrow B(r)$, a Brownian motion with long-run covariance $\Omega=\Sigma+\Lambda+\Lambda^\top$, $\Omega_{xx}$ positive definite and one-sided $\Delta=\Sigma+\Lambda$. Let $\hat\Omega$, $\hat\Delta$ be consistent kernel estimates, $y_t^+=y_t-\hat\Omega_{0x}\hat\Omega_{xx}^{-1}\Delta x_t$ and $\hat\Delta_{x0}^+=\hat\Delta_{x0}-\hat\Delta_{xx}\hat\Omega_{xx}^{-1}\hat\Omega_{x0}$.

**Theorem (Phillips and Hansen 1990).** The estimator $\hat\beta^+=(\sum_tx_tx_t^\top)^{-1}(\sum_tx_ty_t^+-T\hat\Delta_{x0}^+)$ satisfies

$$
T(\hat\beta^+-\beta)\Rightarrow\Big(\int_0^1B_xB_x^\top\Big)^{-1}\int_0^1B_x\,dB_{0\cdot x},
$$

where $B_{0\cdot x}=B_0-\Omega_{0x}\Omega_{xx}^{-1}B_x$ is independent of $B_x$, so the limit is mixed normal with conditional variance $\omega_{0\cdot x}(\int B_xB_x^\top)^{-1}$, $\omega_{0\cdot x}=\omega_{00}-\Omega_{0x}\Omega_{xx}^{-1}\Omega_{x0}>0$. Wald statistics for $q$ linear restrictions using $\hat\omega_{0\cdot x}$ converge to $\chi^2_q$.

## Depends on

- [Integrated vector processes and Engle-Granger cointegration](../../cointegration-and-vecm/integrated-processes-and-cointegration.md)

## Proof depends on

- [Superconsistency of the OLS cointegrating regression](../../cointegration-and-vecm/engle-granger-two-step-superconsistency.md)
- [Andrews optimal kernel and bandwidth for HAC estimation](andrews-hac-optimal-kernel-bandwidth.md)

## Expansion

- Derive the OLS limit, which contains a second-order bias from endogeneity and serial correlation.
- Show the transformation $y_t^+$ removes the long-run correlation between errors and regressor innovations and the term $T\hat\Delta_{x0}^+$ removes the serial-correlation bias.
- Use independence of $B_{0\cdot x}$ and $B_x$ to obtain mixed normality and chi-square Wald limits.

## Sources

- P. C. B. Phillips and B. E. Hansen (1990), [Statistical Inference in Instrumental Variables Regression with I(1) Processes](https://doi.org/10.2307/2297545), The Review of Economic Studies 57(1), 99-125.
