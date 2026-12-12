# Kocherlakota zero expected wealth taxes

With private and evolving skills, the constrained-efficient allocation can be implemented with linear wealth taxes that average zero across agents each period and are lower for those whose labor income turns out high.

**Setting.** Time $t=0,\dots,\mathcal T$, discount factor $\beta\in(0,1)$, gross return $R>0$. Skills follow an arbitrary stochastic process with finite support in $(0,\infty)$ and are private. Preferences are $\sum_t\beta^t[u(c_t)-v(y_t/\theta_t)]$ with $u$ twice differentiable, strictly increasing and strictly concave. A constrained-efficient allocation $(c_t,y_t)$ is interior and satisfies the inverse Euler equation

$$
\frac{1}{u^{\prime}(c_t)}=\frac{1}{\beta R}\,\mathbb E_t\!\left[\frac{1}{u^{\prime}(c_{t+1})}\right].
$$

**Theorem (Kocherlakota 2005).** Define the wealth tax rate on gross asset returns at $t+1$ by

$$
1-\tau_{t+1}=\frac{u^{\prime}(c_t)}{\beta R\,u^{\prime}(c_{t+1})}.
$$

Then, together with a history-dependent labor-income tax, these taxes implement the efficient allocation; they satisfy $\mathbb E_t[\tau_{t+1}]=0$; and $\tau_{t+1}$ is strictly decreasing in $c_{t+1}$, hence lower for agents with higher labor income at $t+1$ whenever consumption rises with that income. If $c_{t+1}$ is not $\mathcal F_t$-measurable then $\tau_{t+1}$ is not identically zero.

## Expansion

- Check the agent Euler equation $u^{\prime}(c_t)=\beta R\,\mathbb E_t[(1-\tau_{t+1})u^{\prime}(c_{t+1})]$ holds identically.
- Take expectations of the tax formula and use the inverse Euler equation to get zero mean.
- Construct labor-income taxes so that joint deviations in savings and labor are unprofitable, using the dependence of $\tau_{t+1}$ on realized income.

## Depends on

- [Albanesi-Sleet implementation by wealth and income taxes](albanesi-sleet-wealth-income-taxes.md)

## Proof depends on

- [Albanesi-Sleet implementation by wealth and income taxes](albanesi-sleet-wealth-income-taxes.md)

## Sources

- Kocherlakota (2005), Zero expected wealth taxes: a Mirrlees approach to dynamic optimal taxation, Econometrica: [doi:10.1111/j.1468-0262.2005.00630.x](https://doi.org/10.1111/j.1468-0262.2005.00630.x)
