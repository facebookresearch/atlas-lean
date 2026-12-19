# Blundell-Bond system GMM under mean stationarity

Blundell and Bond showed that lagged levels become weak instruments for first differences when the autoregressive coefficient nears one or the effect variance dominates, and that under mean stationarity extra level moments restore informative instruments in a system GMM estimator.

**Setting.** The dynamic panel AR(1) model with fixed effects, $T\ge 2$, $N\to\infty$ with $T$ fixed. Mean stationarity: $y_{i0}=\alpha_i/(1-\rho)+e_{i0}$ with $\mathbb{E}[\alpha_ie_{i0}]=0$. For the first-stage computation assume also that $e_{it}=y_{it}-\alpha_i/(1-\rho)$ is covariance stationary with innovation variance $\sigma_u^2>0$, and $\sigma_\alpha^2=\operatorname{Var}(\alpha_i)$.

**Theorem (Blundell and Bond 1998).** (i) For $T=2$, the population regression coefficient of $\Delta y_{i1}$ on $y_{i0}$ is

$$
\pi=(\rho-1)\frac{k}{\sigma_\alpha^2/\sigma_u^2+k},\qquad k=\frac{1-\rho}{1+\rho},
$$

so $\pi\to 0$ as $\rho\to 1$ or $\sigma_\alpha^2/\sigma_u^2\to\infty$, and difference GMM instruments become weak. (ii) Under mean stationarity the level moments

$$
\mathbb{E}\big[\Delta y_{i,t-1}(y_{it}-\rho y_{i,t-1})\big]=0,\qquad t=2,\dots,T,
$$

are valid. With a nonzero stacked population Jacobian, finite second moments of the stacked moments and a positive definite limiting weight matrix, the corresponding system GMM estimator is consistent and asymptotically normal for fixed $|\rho|<1$. (iii) Under covariance stationarity and nonzero innovation variance the population regression coefficient of $y_{i,t-1}$ on $\Delta y_{i,t-1}$ equals $1/2$ for every $|\rho|<1$; this coefficient alone does not establish uniform instrument strength.

## Expansion

- Compute the first-stage coefficient of the differenced equation under stationarity.
- Show mean stationarity implies $\mathbb{E}[\Delta y_{i,t-1}\alpha_i]=0$, giving the level moments.
- Apply GMM asymptotics to the stacked moment system.
- Compute the level first-stage coefficient $\sigma_e^2(1-\rho)/\operatorname{Var}(\Delta e)=1/2$.

## Depends on

- [Arellano-Bond difference GMM for dynamic panels](arellano-bond-difference-gmm.md)
- [Dynamic panel AR(1) model with fixed effects](dynamic-panel-ar1-fixed-effects.md)

## Proof depends on

- [Asymptotic normality of the generalized method of moments estimator](../../gmm-and-moment-conditions/gmm-asymptotic-normality.md)

## Sources

- [R. Blundell and S. Bond, Initial conditions and moment restrictions in dynamic panel data models, Journal of Econometrics 87 (1998), 115-143](https://doi.org/10.1016/s0304-4076(98)00009-8)
- [M. Arellano and O. Bover, Another look at the instrumental variable estimation of error-components models, Journal of Econometrics 68 (1995), 29-51](https://doi.org/10.1016/0304-4076(94)01642-d)
