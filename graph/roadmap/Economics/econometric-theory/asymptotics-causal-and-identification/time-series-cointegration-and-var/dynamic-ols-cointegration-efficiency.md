# Saikkonen-Stock-Watson dynamic OLS efficiency

Augmenting a cointegrating regression with a slowly growing number of leads and lags of the differenced regressors yields an estimator with the same mixed normal limit as Gaussian maximum likelihood, hence asymptotically efficient.

**Setting.** Let $y_t=\beta^\top x_t+u_{0t}$, $\Delta x_t=u_{xt}$ as in the triangular cointegrated system, with $u_{0t}=\sum_{j=-\infty}^\infty\pi_j^\top u_{x,t-j}+e_t$, $\sum_j\lVert\pi_j\rVert<\infty$, and $e_t$ uncorrelated with $u_{xs}$ for all $s,t$, with long-run variance $\omega_e>0$. Let $\hat\beta_D$ be OLS of $\beta$ in

$$
y_t=\beta^\top x_t+\sum_{j=-K}^K\pi_j^\top\Delta x_{t-j}+e_t^K,
$$

with $K=K_T\to\infty$, $K^3/T\to 0$ and $\sqrt{T}\sum_{\lvert j\rvert>K}\lVert\pi_j\rVert\to 0$.

**Theorem (Saikkonen 1991; Stock and Watson 1993).** Then

$$
T(\hat\beta_D-\beta)\Rightarrow\Big(\int_0^1B_xB_x^\top\Big)^{-1}\int_0^1B_x\,dB_e,
$$

with $B_e$ a Brownian motion of variance $\omega_e$ independent of $B_x$; this mixed normal limit coincides with that of the Gaussian maximum likelihood estimator, so $\hat\beta_D$ is asymptotically efficient, and Wald statistics using a consistent estimate of $\omega_e$ are asymptotically chi-square. Stock and Watson extend this to higher-order integrated systems.

## Depends on

- [Integrated vector processes and Engle-Granger cointegration](../../cointegration-and-vecm/integrated-processes-and-cointegration.md)

## Proof depends on

- [Johansen reduced-rank MLE and likelihood-ratio trace test for cointegration](../../cointegration-and-vecm/johansen-reduced-rank-mle-and-trace-test.md)

## Expansion

- Show the leads and lags project out the long-run correlation between $u_{0t}$ and $u_{xt}$, leaving $e_t$ orthogonal at all leads and lags.
- Control the truncation error using the rate conditions on $K$.
- Compare the resulting mixed normal limit with the Gaussian likelihood limit to establish efficiency.

## Sources

- P. Saikkonen (1991), [Asymptotically Efficient Estimation of Cointegration Regressions](https://doi.org/10.1017/s0266466600004217), Econometric Theory 7, 1-21.
- J. H. Stock and M. W. Watson (1993), [A Simple Estimator of Cointegrating Vectors in Higher Order Integrated Systems](https://doi.org/10.2307/2951763), Econometrica 61(4), 783-820.
