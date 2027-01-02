# Albanesi-Sleet implementation by wealth and income taxes

In a dynamic economy where skills are private and independent over time, a constrained-efficient allocation that is recursive in promised utility can be decentralized, under the conditions below, by a tax that depends only on current labor income and current wealth, with no need to track the full history.

**Setting.** Time $t=0,1,\dots$, discount factor $\beta\in(0,1)$, gross return $R$ with $\beta R=1$. Each agent draws skill $\theta_t$ from a finite set $\Theta\subset(0,\infty)$, independently over time and agents, with full-support distribution, privately observed. Period utility is $u(c_t)-v(y_t/\theta_t)$ with $u$ strictly increasing, strictly concave and unbounded below, and $v$ strictly increasing and strictly convex. The constrained-efficient allocation maximizes ex ante utility subject to aggregate resources and incentive compatibility over histories. Assume that it exists and is stationary and recursive in promised utility; independence makes promised utility the only state, but does not ensure existence. That is, there are an interval $I$ of promises, an initial promise $s_0\in I$ and, for each $s\in I$ and each report $j\in\Theta$, consumption $c_j(s)$, earnings $y_j(s)$ and a next promise $s'_j(s)\in I$. They deliver the promise, $s=\mathbb E[u(c_j(s))-v(y_j(s)/j)+\beta s'_j(s)]$ over the skill $j$ drawn, and make truth-telling optimal among all current reports, given the continuation values $s'_j(s)$.

Agents trade a risk-free asset $k_t$ at return $R$, but their wealth is restricted to the values $B(s)$, $s\in I$, of a wealth map $B$, starting from $B(s_0)$. Of the plans of an agent only those are admissible in which the promises $s_t$ with $k_t=B(s_t)$ satisfy $\beta^t\,\mathbb E[s_t]\to0$; the prescribed plan is one of them.

**Theorem (Albanesi and Sleet 2006).** Let $u$ and $B$ be differentiable and $B$ strictly increasing and convex. Suppose that $u'(c_j(s))\,B'(s'_j(s))=\beta$ whenever $s'_j(s)$ is interior to $I$, with the corresponding one-sided inequality at an endpoint, and that $c_j(s)+B(s'_j(s))$ is the same for all reports $j$ with the same earnings $y_j(s)$. Then there is a tax function $T(y,k)$ on current labor income and current wealth that supports the constrained-efficient allocation as a competitive equilibrium, in which agents choose $(c_t,y_t,k_{t+1})$ facing

$$
c_t+k_{t+1}=Rk_t+y_t-T(y_t,k_t),
$$

with wealth $k_t$ a one-to-one function of the promised utility state. It is $T(y_j(s),B(s))=RB(s)+y_j(s)-c_j(s)-B(s'_j(s))$, and all other earnings are excluded, which means that their tax is $+\infty$. The aggregate resource and market-clearing conditions are those of the given allocation.

These conditions on $B$ are sufficient ones and do not follow from independence alone. The result concerns this problem with restricted wealth. Under the budget alone, with unrestricted debt, agents could raise consumption today and roll the debt over for ever.

## Expansion

- Show that the planner's optimum is attained, and use independence to write the planner problem recursively with promised utility as the only state.
- Map promised utility to wealth by a strictly increasing function $B$, derive the conditions on $B$ above in this economy, and define $T(y,k)$ on the realized pairs.
- Extend $T$ off path by the value $+\infty$, so that deviations in $y$ to other earnings are excluded. Finite punitive values do the same only if consumption plus next wealth has a lower bound; the values of $B$ on $I$ need not have one.
- Verify the agent Bellman equation is solved by the efficient policy. First check the savings after each possible report $j$: the next promise $z$ maximizes $u(c_j+B(s'_j)-B(z))+\beta z$, which is concave in $z$, and the condition on $B'$ gives $z=s'_j$. Then use the planner incentive constraints to compare the reports, and $\beta^t\,\mathbb E[s_t]\to0$ to pass to the infinite horizon.

## Depends on

None.

## Proof depends on

None.

## Sources

- Albanesi and Sleet (2006), Dynamic optimal taxation with private information, Review of Economic Studies: [doi:10.1111/j.1467-937x.2006.00367.x](https://doi.org/10.1111/j.1467-937x.2006.00367.x)
