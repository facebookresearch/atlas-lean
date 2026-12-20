# Albanesi-Sleet implementation by wealth and income taxes

In a dynamic economy where skills are private and independent over time, the constrained-efficient allocation can be decentralized by a tax that depends only on current labor income and current wealth, with no need to track the full history.

**Setting.** Time $t=0,1,\dots$, discount factor $\beta\in(0,1)$, gross return $R$ with $\beta R=1$. Each agent draws skill $\theta_t$ from a finite set $\Theta\subset(0,\infty)$, independently over time and agents, with full-support distribution, privately observed. Period utility is $u(c_t)-v(y_t/\theta_t)$ with $u$ strictly increasing, strictly concave and unbounded below, and $v$ strictly increasing and strictly convex. The constrained-efficient allocation maximizes ex ante utility subject to aggregate resources and incentive compatibility over histories; by independence it has a recursive form in promised utility. Agents trade a risk-free asset $k_t$ at return $R$.

**Theorem (Albanesi and Sleet 2006).** There is a tax function $T(y,k)$ on current labor income and current wealth such that, in the competitive equilibrium in which agents choose $(c_t,y_t,k_{t+1})$ facing

$$
c_t+k_{t+1}=Rk_t+y_t-T(y_t,k_t),
$$

the equilibrium allocation equals the constrained-efficient allocation, with wealth $k_t$ a one-to-one function of the promised utility state.

## Expansion

- Use independence to write the planner problem recursively with promised utility as the only state.
- Map promised utility to wealth by a strictly increasing function and define $T(y,k)$ on the realized pairs.
- Extend $T$ off path with punitive values so deviations in $y$ are unprofitable.
- Verify the agent Bellman equation is solved by the efficient policy using the planner incentive constraints.

## Depends on

None.

## Proof depends on

None.

## Sources

- Albanesi and Sleet (2006), Dynamic optimal taxation with private information, Review of Economic Studies: [doi:10.1111/j.1467-937x.2006.00367.x](https://doi.org/10.1111/j.1467-937x.2006.00367.x)
