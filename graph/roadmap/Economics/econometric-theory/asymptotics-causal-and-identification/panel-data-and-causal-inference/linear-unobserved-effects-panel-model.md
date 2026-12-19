# Linear unobserved-effects panel model

The linear unobserved-effects model is the basic panel regression in which every cross-sectional unit carries a time-invariant unobserved effect; its random-effects and fixed-effects versions differ only in whether that effect may be correlated with the regressors.

**Setting.** Units $i=1,\dots,N$ are drawn independently from a common population and observed in periods $t=1,\dots,T$ with $T\ge 2$ fixed. For each unit we observe $y_{it}\in\mathbb{R}$ and $x_{it}\in\mathbb{R}^K$, and write $x_i=(x_{i1},\dots,x_{iT})$.

**Definition (Linear unobserved-effects model).** The model is

$$
y_{it}=x_{it}'\beta+\alpha_i+u_{it},\qquad i=1,\dots,N,\ t=1,\dots,T,
$$

with $\beta\in\mathbb{R}^K$, a scalar unobserved effect $\alpha_i$ and an idiosyncratic error $u_{it}$. The regressors are strictly exogenous if

$$
\mathbb{E}[u_{it}\mid x_i,\alpha_i]=0\qquad\text{for all }t=1,\dots,T.
$$

- Random effects: in addition $\operatorname{Cov}(x_{is},\alpha_i)=0$ for all $s$, so $\alpha_i+u_{it}$ is a composite error uncorrelated with every regressor.
- Fixed effects: the joint law of $(\alpha_i,x_i)$ is left unrestricted.

**Conventions.** Write $\bar y_i=T^{-1}\sum_{t}y_{it}$ and $\ddot y_{it}=y_{it}-\bar y_i$, and similarly for $x$. The within transformation removes $\alpha_i$, and $\beta$ is identified under fixed effects when $\sum_t\mathbb{E}[\ddot x_{it}\ddot x_{it}']$ is nonsingular, which rules out time-invariant regressors and a separate intercept.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Y. Mundlak, On the Pooling of Time Series and Cross Section Data, Econometrica 46 (1978), 69ff.](https://doi.org/10.2307/1913646)
- [G. Chamberlain, Multivariate regression models for panel data, Journal of Econometrics 18 (1982), 5-46](https://doi.org/10.1016/0304-4076(82)90094-x)
