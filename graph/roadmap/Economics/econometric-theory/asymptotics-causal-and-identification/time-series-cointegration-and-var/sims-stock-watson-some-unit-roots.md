# Sims-Stock-Watson inference with some unit roots

In OLS estimation of autoregressions with some unit roots, coefficients that can be written as coefficients on zero-mean stationary regressors are root-T normal with chi-square Wald tests, while other combinations have faster nonstandard limits.

**Setting.** Let $y_t=\Pi z_t+\varepsilon_t$, where $z_t$ stacks lags of $y_t\in\mathbb{R}^n$ and possibly a constant and trend, $y_t$ has some unit roots, and $\varepsilon_t$ is a martingale difference with $E[\varepsilon_t\varepsilon_t^\top\mid\mathcal{F}_{t-1}]=\Sigma$ positive definite and bounded $4+\delta$ moments. There is a nonsingular $D$ with $z_t^*=Dz_t=(z_{1t}^{*\top},\dots)^\top$, where $z_{1t}^*$ is zero-mean stationary and the remaining blocks are a constant, integrated components and deterministic trends, with scaling

$$
\Upsilon_T=\operatorname{diag}(T^{1/2}I,\,T^{1/2},\,TI,\,T^{3/2}).
$$

**Theorem (Sims, Stock and Watson 1990).** With $\Pi^*=\Pi D^{-1}$, $(\hat\Pi^*-\Pi^*)\Upsilon_T$ converges jointly; the block multiplying $z_{1t}^*$ is asymptotically normal and independent of the other blocks. Hence a set of linear restrictions on $\Pi$ that can be written as restrictions on the coefficients of $z_{1t}^*$ alone has an asymptotically chi-square Wald statistic, while other restrictions generally have nonstandard limits given by functionals of Brownian motion. In particular, when all components of $y_t$ are integrated of order one with no drift, the test of $A_p=0$ in a VAR($p$) with $p\ge 2$ is asymptotically chi-square.

## Depends on

- [Integrated vector processes and Engle-Granger cointegration](../../cointegration-and-vecm/integrated-processes-and-cointegration.md)

## Proof depends on

None.

## Expansion

- Construct the canonical transformation $D$ separating stationary, constant, stochastic-trend and deterministic-trend regressors.
- Derive joint limits of the scaled moment matrix and of the score, with block-diagonal limiting structure for the stationary block.
- Translate restrictions on $\Pi$ into restrictions on $\Pi^*$ and read off which Wald statistics are chi-square.

## Sources

- C. A. Sims, J. H. Stock and M. W. Watson (1990), [Inference in Linear Time Series Models with some Unit Roots](https://doi.org/10.2307/2938337), Econometrica 58(1), 113-144.
