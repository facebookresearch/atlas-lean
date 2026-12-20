# Consistency and asymptotic normality of the GARCH(1,1) QMLE

Under the stated identification and innovation moment conditions, Gaussian quasi-maximum likelihood estimation of GARCH(1,1) is consistent and asymptotically normal in a strictly stationary model, including integrated GARCH and some models with infinite observed variance. Finite fourth moments of standardized innovations, not of the observed series, are needed for the displayed normal limit.

**Setting.** Let $\varepsilon_t=\sigma_tz_t$, $\sigma_t^2=\omega+\alpha\varepsilon_{t-1}^2+\beta\sigma_{t-1}^2$, with $z_t$ i.i.d., $Ez_t=0$, $Ez_t^2=1$, $z_t^2$ nondegenerate, and true $\theta_0=(\omega_0,\alpha_0,\beta_0)$ with $\omega_0>0$, $\alpha_0>0$, $\beta_0\ge 0$ in the interior of a compact $\Theta\subset(0,\infty)\times(0,\infty)\times[0,1)$, and

$$
E\log(\beta_0+\alpha_0z_t^2)<0.
$$

The QMLE maximizes $L_T(\theta)=-\tfrac12\sum_{t=1}^T(\log\sigma_t^2(\theta)+\varepsilon_t^2/\sigma_t^2(\theta))$ with a fixed initial condition.

**Theorem (Lee and Hansen 1994; Lumsdaine 1996).** Under the moment conditions of these papers on $z_t$ (including $Ez_t^4<\infty$ for normality, and additional moments in Lumsdaine's i.i.d. setting), the QMLE $\hat\theta_T$ is consistent and

$$
\sqrt{T}(\hat\theta_T-\theta_0)\xrightarrow{d}N\big(0,(Ez_t^4-1)A_0^{-1}\big),\qquad A_0=E\Big[\frac{1}{\sigma_t^4}\frac{\partial\sigma_t^2}{\partial\theta}\frac{\partial\sigma_t^2}{\partial\theta^\top}\Big],
$$

evaluated at $\theta_0$, with $A_0$ positive definite, covering the integrated case $\alpha_0+\beta_0=1$. Lee and Hansen allow dependent, non-identically distributed rescaled innovations with a sandwich covariance.

## Depends on

- [Extremum estimator](../extremum-gmm-and-empirical-likelihood/extremum-estimator.md)

## Proof depends on

None.

## Expansion

- Use the log-moment condition to show existence of a strictly stationary ergodic solution and that the effect of initial conditions vanishes.
- Prove consistency from uniform convergence of the normalized likelihood and identification.
- Show score and Hessian ratios $\sigma_t^{-2}\partial\sigma_t^2/\partial\theta$ have finite moments of all orders without moments of $\varepsilon_t$, then apply a martingale central limit theorem.

## Sources

- S.-W. Lee and B. E. Hansen (1994), [Asymptotic Theory for the GARCH(1,1) Quasi-Maximum Likelihood Estimator](https://doi.org/10.1017/s0266466600008215), Econometric Theory 10, 29-52.
- R. L. Lumsdaine (1996), [Consistency and Asymptotic Normality of the Quasi-Maximum Likelihood Estimator in IGARCH(1,1) and Covariance Stationary GARCH(1,1) Models](https://doi.org/10.2307/2171862), Econometrica 64(3), 575-596.
