# Local-to-unity Ornstein-Uhlenbeck asymptotics of autoregression

For an autoregression with root local to unity, the scaled process converges to an Ornstein-Uhlenbeck process and the normalized least-squares error converges to a ratio of its stochastic integrals, unifying stationary, unit-root and explosive local behavior.

**Setting.** Let $y_t=\rho_Ty_{t-1}+u_t$, $t=1,\dots,T$, $y_0=0$ (or $O_p(1)$), $\rho_T=1+c/T$ with fixed $c\in\mathbb{R}$, where $u_t$ is weakly dependent with $T^{-1/2}\sum_{t\le\lfloor Tr\rfloor}u_t\Rightarrow\sigma W(r)$, $\sigma^2>0$ the long-run variance, $T^{-1}\sum_{t=1}^T u_t^2\xrightarrow{p}\sigma_u^2>0$, and $\lambda=(\sigma^2-\sigma_u^2)/2$. Let $J_c(r)=\int_0^re^{(r-s)c}dW(s)$, which solves $dJ_c=cJ_c\,dr+dW$, $J_c(0)=0$.

**Theorem (Phillips 1987; Chan and Wei 1987).** Then $T^{-1/2}y_{\lfloor Tr\rfloor}\Rightarrow\sigma J_c(r)$ on $[0,1]$ and, for the least-squares estimator $\hat\rho$,

$$
T(\hat\rho-\rho_T)\Rightarrow\frac{\int_0^1J_c\,dW+\lambda/\sigma^2}{\int_0^1J_c^2\,dr}.
$$

For $c=0$, $J_0=W$ and the limit reduces to the unit-root Dickey-Fuller functional; for i.i.d. innovations $\lambda=0$.

## Depends on

None.

## Proof depends on

None.

## Expansion

- Write $y_t=\sum_{j\le t}\rho_T^{t-j}u_j$ and use $\rho_T^{\lfloor Tr\rfloor}\to e^{cr}$ uniformly to obtain the Ornstein-Uhlenbeck limit by continuous mapping.
- Show $T^{-2}\sum y_{t-1}^2\Rightarrow\sigma^2\int J_c^2$ and $T^{-1}\sum y_{t-1}u_t\Rightarrow\sigma^2\int J_c\,dW+\lambda$.
- Combine jointly and apply the continuous mapping theorem to the ratio.

## Sources

- P. C. B. Phillips (1987), [Towards a Unified Asymptotic Theory for Autoregression](https://doi.org/10.2307/2336692), Biometrika 74(3), 535-547.
- N. H. Chan and C. Z. Wei (1987), [Asymptotic Inference for Nearly Nonstationary AR(1) Processes](https://doi.org/10.1214/aos/1176350492), The Annals of Statistics 15(3), 1050-1063.
