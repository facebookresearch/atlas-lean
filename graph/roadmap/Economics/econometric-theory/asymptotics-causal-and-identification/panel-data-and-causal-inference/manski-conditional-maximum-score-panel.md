# Manski conditional maximum score for binary panels

Manski showed that in binary panels with individual effects and time-stationary but otherwise unrestricted errors, the direction of change in the outcome has the sign of the index change, identifying the slope up to scale and making the conditional maximum score estimator strongly consistent.

**Setting.** Two periods, $y_{it}=1\{x_{it}'\beta+\alpha_i+u_{it}>0\}$, units independent and identically distributed. Conditional on $(x_i,\alpha_i)$, $u_{i1}$ and $u_{i2}$ have the same distribution, whose support is $\mathbb{R}$; their dependence and the law of $\alpha_i$ are unrestricted. Let $\Delta y_i=y_{i2}-y_{i1}$ and $\Delta x_i=x_{i2}-x_{i1}$. Assume the support of $\Delta x_i$ is not contained in a proper linear subspace, some component of $\Delta x_i$ has a nonzero coefficient and an everywhere positive density given the other components, and normalize $\|\beta\|=1$.

**Theorem (Manski 1987).** For almost every $(x_i,\alpha_i)$,

$$
\operatorname{sgn}\big(\mathbb{E}[\Delta y_i\mid x_i,\alpha_i]\big)=\operatorname{sgn}(\Delta x_i'\beta),
$$

and hence $\operatorname{sgn}(\mathbb{E}[\Delta y_i\mid x_i])=\operatorname{sgn}(\Delta x_i'\beta)$. Consequently $\beta$ is identified on the unit sphere, and the estimator maximizing $N^{-1}\sum_i\operatorname{sgn}(\Delta x_i'b)\Delta y_i$ over $\|b\|=1$ is strongly consistent.

## Expansion

- Note $\mathbb{E}[\Delta y_i\mid x_i,\alpha_i]=\Pr(y_{i2}=1\mid\cdot)-\Pr(y_{i1}=1\mid\cdot)$ and use stationarity with full support to compare the two index values.
- Integrate over $\alpha_i$, using that the sign does not depend on $\alpha_i$.
- Show the population score criterion is uniquely maximized at $\beta$ under the support conditions and apply the maximum score consistency argument.

## Depends on

- [Single-index binary response model](../nonparametric-and-semiparametric-theory/single-index-binary-response-model.md)

## Proof depends on

- [Manski maximum score consistency](../nonparametric-and-semiparametric-theory/manski-maximum-score-consistency.md)

## Sources

- [C. F. Manski, Semiparametric Analysis of Random Effects Linear Models from Binary Panel Data, Econometrica 55 (1987), 357ff.](https://doi.org/10.2307/1913240)
