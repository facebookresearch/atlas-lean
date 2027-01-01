# Unemployment insurance problem with hidden search effort

An insurer funds a risk-averse unemployed worker who cannot save and whose job-search effort is unobservable; it chooses benefits during unemployment and taxes after re-employment to deliver a promised utility at least cost, subject to the worker choosing effort optimally.

**Setting.** Time is discrete, $t=0,1,2,\dots$, with discount factor $\beta\in(0,1)$. Per-period utility is $u(c)-a$, where $u$ is twice continuously differentiable, strictly increasing and strictly concave and $a\ge0$ is search effort. An unemployed worker exerting effort $a$ in period $t$ is employed from $t+1$ on with probability $p(a)\in[0,1)$, where $p$ is continuous on $[0,\infty)$, twice continuously differentiable, strictly increasing and strictly concave on $(0,\infty)$. The right derivative at zero may be infinite. In the separate exogenous-hazard benchmark, take $p(a)\equiv p_0\in(0,1)$ and omit the strict shape restrictions. Employment is absorbing and pays wage $w>0$. The worker has no access to saving or borrowing. Effort is private; employment status and spell duration are observable.

**Definition (UI problem with hidden effort).** A contract specifies a benefit $b_t$ for an unemployed worker in period $t$ of the spell and a constant per-period tax $\tau_t$ on a worker re-employed after a spell of length $t$. Given the contract, the value of being unemployed at $t$ is

$$
V^u_t=\max_{a\ge0}\Big\{u(b_t)-a+\beta\big[p(a)V^e_{t+1}+(1-p(a))V^u_{t+1}\big]\Big\},\qquad V^e_{t}=\frac{u(w-\tau_{t})}{1-\beta}.
$$

The insurer discounts at $\beta$ and minimizes expected discounted net payments subject to $V^u_0\ge V$. Let $C(v)$ be the least cost of delivering utility exactly $v$, that is of contracts with $V^u_0=v$. The insurer's value for the bound $V$ is then the infimum of $C(v)$ over the utilities $v\ge V$ that can be delivered. It can lie below $C(V)$, because a higher utility can be cheaper: it can come from higher consumption after re-employment, which makes the worker search. The recursion is for exact promises, including the continuation value $V^u$. With $W(V^e)=\big(u^{-1}((1-\beta)V^e)-w\big)/(1-\beta)$ the cost of delivering $V^e$ to an employed worker, the cost function solves, for promises $V$ that can be delivered with equality and for which the minima are attained,

$$
C(V)=\min_{a,b,V^u,V^e}\Big\{b+\beta\big[(1-p(a))C(V^u)+p(a)W(V^e)\big]\Big\}
$$

subject to promise keeping $V=u(b)-a+\beta[p(a)V^e+(1-p(a))V^u]$ and incentive compatibility $a\in\arg\max_{a'\ge0}\{-a'+\beta[p(a')V^e+(1-p(a'))V^u]\}$. For interior effort the latter reduces to $\beta p'(a)(V^e-V^u)=1$. The case $\tau_t\equiv0$ is the benefit-only problem; the case of observable effort drops the incentive constraint. Where a minimum is not attained, read $C$ and the right-hand side of the recursion as infima.

## Depends on

None.

## Proof depends on

None.

## Sources

- Hopenhayn and Nicolini (1997), Optimal unemployment insurance, Journal of Political Economy: [doi:10.1086/262078](https://doi.org/10.1086/262078)
