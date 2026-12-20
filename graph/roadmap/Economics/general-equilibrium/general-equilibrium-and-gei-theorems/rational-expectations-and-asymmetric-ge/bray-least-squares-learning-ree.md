# Bray least squares learning of REE

In a repeated asset market where informed traders observe a signal and uninformed traders learn the price-payoff relation by ordinary least squares, the uninformed traders' estimates converge almost surely to the rational expectations equilibrium coefficients.

**Setting.** In periods $t=1,2,\dots$ a risky asset with payoff $\theta_t$ and a riskless numeraire are traded; the pairs $(\theta_t,y_t)$ are i.i.d. jointly normal, where informed traders, a fixed fraction $\lambda\in(0,1)$ of the population, observe the signal $y_t$. All traders have CARA utility with absolute risk aversion $a>0$, and per-capita supply is i.i.d. normal and independent of $(\theta_t,y_t)$. Uninformed traders forecast $\mathbb{E}[\theta_t\mid P_t]$ by $\alpha_{t-1}+\beta_{t-1}P_t$, where $(\alpha_{t-1},\beta_{t-1})$ is the OLS regression of $\theta_s$ on $P_s$ over $s<t$. Given the forecast rule, $P_t$ clears the market, which defines the map $T$ from perceived to actual regression coefficients. Initialize the regression with a nonsingular information matrix and specify the perceived payoff variance used in CARA demands, as in the source's sequential learning rule. The REE is the fixed point $(\alpha^*,\beta^*)$ of $T$. Impose the global stability restriction $k>-1$ for the observation-by-observation updating rule, where $k$ is Bray's learning-feedback parameter.

**Theorem (Bray 1982).** With probability one,

$$
(\alpha_t,\beta_t)\longrightarrow(\alpha^*,\beta^*)\qquad\text{as }t\to\infty,
$$

so the temporary-equilibrium prices converge to the noisy rational expectations price function of the market.

## Expansion

- Derive $T$ explicitly from CARA-normal demands and market clearing, and locate its fixed point.
- Write the OLS recursion as a stochastic approximation with decreasing gain $1/t$ driven by $T(\alpha,\beta)-(\alpha,\beta)$.
- Verify that the associated ordinary differential equation is globally stable at the REE, using the slope of $T$ below one.
- Conclude almost-sure convergence by a martingale argument controlling the noise terms.

## Depends on

- [Noisy rational expectations price function](noisy-ree-price-function.md)

## Proof depends on

None.

## Sources

- Bray, M. (1982). [Learning, estimation, and the stability of rational expectations, *Journal of Economic Theory* 26, 318-339](https://doi.org/10.1016/0022-0531(82)90007-2).
