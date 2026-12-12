# Dynamic panel AR(1) model with fixed effects

The dynamic panel AR(1) model adds a lagged dependent variable to a panel with unit-specific effects; since the lag is correlated with the effect, strict exogeneity fails and identification rests on sequential moment conditions in first differences.

**Setting.** Units are independent and identically distributed; for each unit we observe $y_{i0},y_{i1},\dots,y_{iT}$ with $T\ge 2$, and asymptotics take $N\to\infty$ with $T$ fixed unless stated otherwise.

**Definition (Dynamic AR(1) panel model).** The model is

$$
y_{it}=\rho\,y_{i,t-1}+\alpha_i+u_{it},\qquad t=1,\dots,T,\quad |\rho|<1,
$$

where $\mathbb{E}[u_{it}]=0$, $\mathbb{E}[u_{it}u_{is}]=0$ for $s\neq t$, $\mathbb{E}[\alpha_iu_{it}]=0$ and $\mathbb{E}[y_{i0}u_{it}]=0$ for all $t\ge 1$. With $\Delta u_{it}=u_{it}-u_{i,t-1}$ these imply the sequential moment conditions

$$
\mathbb{E}[y_{is}\,\Delta u_{it}]=0,\qquad 0\le s\le t-2,\ 2\le t\le T,
$$

which number $T(T-1)/2$.

**Conventions.** The law of $\alpha_i$ and its correlation with $y_{i0}$ are unrestricted. Mean stationarity, when imposed, means $y_{i0}=\alpha_i/(1-\rho)+e_{i0}$ with $\mathbb{E}[\alpha_ie_{i0}]=0$. The within estimator is inconsistent for fixed $T$, with bias of order $1/T$ (the Nickell bias).

## Depends on

- [Linear unobserved-effects panel model](linear-unobserved-effects-panel-model.md)

## Proof depends on

None.

## Sources

- [M. Arellano and S. Bond, Some Tests of Specification for Panel Data: Monte Carlo Evidence and an Application to Employment Equations, Review of Economic Studies 58 (1991), 277ff.](https://doi.org/10.2307/2297968)
