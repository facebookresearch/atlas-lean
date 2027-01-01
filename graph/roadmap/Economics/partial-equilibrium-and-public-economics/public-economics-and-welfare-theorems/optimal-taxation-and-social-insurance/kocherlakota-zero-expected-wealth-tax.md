# Kocherlakota zero expected wealth taxes

With private and evolving skills, the constrained-efficient allocation can be implemented, under the conditions below on what is observed and which assets are held, with linear wealth taxes that have expectation zero given each preceding history and, among agents with the same history, are lower for those with higher consumption, hence for those with higher labor income when consumption rises with it.

**Setting.** Time $t=0,\dots,\mathcal T$, discount factor $\beta\in(0,1)$, gross return $R>0$. Skills follow an arbitrary stochastic process with finite support in $(0,\infty)$ and are private; $\mathcal F_t$ is the information in their history up to $t$ and $\mathbb E_t$ the expectation given it. Preferences are $\sum_t\beta^t[u(c_t)-v(y_t/\theta_t)]$ with $u$ twice differentiable, strictly increasing and strictly concave. A constrained-efficient allocation $(c_t,y_t)$ is interior, incentive compatible against every strategy of reports adapted to the skill history, and satisfies the inverse Euler equation

$$
\frac{1}{u^{\prime}(c_t)}=\frac{1}{\beta R}\,\mathbb E_t\!\left[\frac{1}{u^{\prime}(c_{t+1})}\right].
$$

The history of labor income is observed and reveals the reports made. (It is enough that every adapted choice among the income histories of the allocation comes from a strategy of reports, and that the taxes below are single-valued on these histories.) Agents choose among the income histories of the allocation. They hold assets $a_t$ at return $R$ with $a_0=a_{\mathcal T+1}=0$; the prescribed assets are zero at all times.

**Theorem (Kocherlakota 2005).** Define the wealth tax rate on gross asset returns at $t+1$ by

$$
1-\tau_{t+1}=\frac{u^{\prime}(c_t)}{\beta R\,u^{\prime}(c_{t+1})}.
$$

Then, together with a history-dependent labor-income tax, these taxes implement the efficient allocation under the conditions above; they satisfy $\mathbb E_t[\tau_{t+1}]=0$; and $\tau_{t+1}$ is strictly decreasing in $c_{t+1}$ with the history up to $t$ held fixed, hence lower for agents with the same history and higher labor income at $t+1$ whenever consumption rises with that income. If $c_{t+1}$ is not $\mathcal F_t$-measurable then $\tau_{t+1}$ is not identically zero. The average of $\tau_{t+1}$ across agents is zero too if the agents with each common history realize its conditional law exactly; with a common shock it need not be.

## Expansion

- Check the agent Euler equation $u^{\prime}(c_t)=\beta R\,\mathbb E_t[(1-\tau_{t+1})u^{\prime}(c_{t+1})]$ holds identically.
- Take conditional expectations of the tax formula and use the inverse Euler equation to get zero conditional mean.
- Construct labor-income taxes so that joint deviations in savings and labor are unprofitable. Let the tax at an income history be $y_t-c_t$, so that disposable earnings equal the prescribed consumption. An agent who follows any income history of the allocation, with prescribed consumption $c_t$, and holds assets $a_t$ consumes $c'_t=c_t+R(1-\tau_t)a_t-a_{t+1}$, without the return at $t=0$. Multiply $c'_t-c_t$ by $\beta^tu'(c_t)$ and sum over $t$: by the formula for $\tau_{t+1}$ consecutive asset terms cancel along each path. As $u$ is concave, the assets therefore bring no gain over the same income history without them, and incentive compatibility finishes the comparison.

## Depends on

None.

## Proof depends on

None.

## Related topics

- [Albanesi-Sleet implementation by wealth and income taxes](albanesi-sleet-wealth-income-taxes.md), for skills that are independent over time and an infinite horizon

## Sources

- Kocherlakota (2005), Zero expected wealth taxes: a Mirrlees approach to dynamic optimal taxation, Econometrica: [doi:10.1111/j.1468-0262.2005.00630.x](https://doi.org/10.1111/j.1468-0262.2005.00630.x)
