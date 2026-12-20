# Phillips-Perron semiparametric unit-root tests

Correcting the Dickey-Fuller coefficient and t statistics with kernel estimates of the long-run and short-run innovation variances yields unit-root tests whose limits are the Dickey-Fuller functionals of Brownian motion under weakly dependent innovations.

**Setting.** Let $y_t=\alpha y_{t-1}+u_t$, $t=1,\dots,T$, with $y_0=O_p(1)$ and null $\alpha=1$. Assume $E u_t=0$, $\sup_tE\lvert u_t\rvert^\beta<\infty$ for some $\beta>2$, $u_t$ strong mixing with coefficients $\alpha_m$ satisfying $\sum_m\alpha_m^{1-2/\beta}<\infty$, and positive limits $\sigma^2=\lim T^{-1}E(\sum_{t\le T}u_t)^2$ and $\sigma_u^2=\lim T^{-1}\sum_tEu_t^2$. Let $\hat\alpha$ and $t_{\hat\alpha}$ be the OLS estimate and t statistic, $s_u^2=T^{-1}\sum\hat u_t^2$, and $s_{Tl}^2=s_u^2+2T^{-1}\sum_{s=1}^l(1-\tfrac{s}{l+1})\sum_{t=s+1}^T\hat u_t\hat u_{t-s}$ with $l\to\infty$, $l=o(T^{1/4})$.

**Theorem (Phillips and Perron 1988).** With $m_T=T^{-2}\sum_ty_{t-1}^2$,

$$
Z_\alpha=T(\hat\alpha-1)-\frac{s_{Tl}^2-s_u^2}{2m_T}\Rightarrow\frac{\tfrac12(W(1)^2-1)}{\int_0^1W(r)^2dr},
$$

$$
Z_t=\frac{s_u}{s_{Tl}}t_{\hat\alpha}-\frac{s_{Tl}^2-s_u^2}{2s_{Tl}m_T^{1/2}}\Rightarrow\frac{\tfrac12(W(1)^2-1)}{(\int_0^1W(r)^2dr)^{1/2}},
$$

where $W$ is standard Brownian motion. These displays are for a regression without deterministic regressors. In a regression with deterministic regressors $d(r)=1$ or $d(r)=(1,r)^\top$, set $c=(\int_0^1d(r)d(r)^\top\,dr)^{-1}\int_0^1d(r)W(r)\,dr$ and $W_d(r)=W(r)-d(r)^\top c$. In the two limits replace the numerator by $\int_0^1 W(r)\,dW(r)-c^\top\int_0^1 d(r)\,dW(r)$ and replace $\int_0^1 W(r)^2\,dr$ by $\int_0^1 W_d(r)^2\,dr$.

## Depends on

None.

## Proof depends on

- [Local-to-unity Ornstein-Uhlenbeck asymptotics of autoregression](local-to-unity-ou-asymptotics.md)
- [Andrews optimal kernel and bandwidth for HAC estimation](andrews-hac-optimal-kernel-bandwidth.md)

## Expansion

- Apply the invariance principle and the case $c=0$ of the local-to-unity limits to get $T(\hat\alpha-1)\Rightarrow(\int W\,dW+\lambda/\sigma^2)/\int W^2$ with $\lambda=(\sigma^2-\sigma_u^2)/2$.
- Show $s_u^2\to\sigma_u^2$ and $s_{Tl}^2\to\sigma^2$ in probability.
- Verify the corrections remove the $\lambda$ term and rescale to standard Brownian motion.

## Sources

- P. C. B. Phillips and P. Perron (1988), [Testing for a unit root in time series regression](https://doi.org/10.1093/biomet/75.2.335), Biometrika 75(2), 335-346.
