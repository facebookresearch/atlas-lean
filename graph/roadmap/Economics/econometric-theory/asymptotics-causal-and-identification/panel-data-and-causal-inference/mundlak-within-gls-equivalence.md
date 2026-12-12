# Mundlak equivalence of GLS and the within estimator

Mundlak showed that when the individual effect may depend linearly on the time averages of the regressors, generalized least squares on the random-effects model augmented with those averages reproduces the within estimator exactly, so fixed effects is GLS under correlated random effects.

**Setting.** The linear unobserved-effects model with a balanced panel, $T\ge 2$, and time-varying regressors. Correlated random effects: $\alpha_i=\bar x_i'\pi+w_i$ with $\mathbb{E}[w_i\mid x_i]=0$, $\operatorname{Var}(w_i\mid x_i)=\sigma_w^2\ge 0$, $\operatorname{Var}(u_i\mid x_i,w_i)=\sigma_u^2I_T$ with $\sigma_u^2>0$. The augmented model is $y_{it}=x_{it}'\beta+\bar x_i'\pi+w_i+u_{it}$ with error covariance $\Omega=\sigma_u^2I_T+\sigma_w^2\iota\iota'$. Assume $\sum_{i,t}\ddot x_{it}\ddot x_{it}'$ and $\sum_i\bar x_i\bar x_i'$ are nonsingular.

**Theorem (Mundlak 1978).** For every $\sigma_u^2>0$ and $\sigma_w^2\ge 0$, the GLS estimator of $(\beta,\pi)$ in the augmented model satisfies

$$
\hat\beta_{\mathrm{GLS}}=\hat\beta_W=\Big(\sum_{i=1}^N\sum_{t=1}^T\ddot x_{it}\ddot x_{it}'\Big)^{-1}\sum_{i=1}^N\sum_{t=1}^T\ddot x_{it}\ddot y_{it},\qquad \hat\pi_{\mathrm{GLS}}=\hat\beta_B-\hat\beta_W,
$$

where $\hat\beta_B$ is the between estimator from regressing $\bar y_i$ on $\bar x_i$.

**Proof idea.** With $P=\iota\iota'/T$ and $Q=I_T-P$, one has $\Omega^{-1/2}\propto Q+\theta P$ with $\theta=\sigma_u/(\sigma_u^2+T\sigma_w^2)^{1/2}>0$. The transformed regressor blocks are $QX_i+\theta PX_i$ and $\theta PX_i$; since $QP=0$, the normal equations separate into a within block and a between block.

## Depends on

- [Linear unobserved-effects panel model](linear-unobserved-effects-panel-model.md)

## Proof depends on

None.

## Sources

- [Y. Mundlak, On the Pooling of Time Series and Cross Section Data, Econometrica 46 (1978), 69ff.](https://doi.org/10.2307/1913646)
