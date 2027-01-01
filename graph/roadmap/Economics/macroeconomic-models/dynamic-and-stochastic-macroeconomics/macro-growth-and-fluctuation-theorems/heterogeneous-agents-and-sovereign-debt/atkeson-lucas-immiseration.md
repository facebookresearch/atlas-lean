# Atkeson-Lucas immiseration under private information

In efficient allocations of a constant endowment among agents who privately observe i.i.d. taste shocks and have constant relative risk aversion, the cross-sectional distribution of utility entitlements spreads out without bound if entitlements are measured by the logarithm of the constant consumption that gives the same utility, and almost every agent's consumption tends to its lower bound although average consumption is constant.

**Setting.** A continuum of agents has utility $\mathbb{E}_0\sum_{t\ge0}\beta^t\theta_tu(c_t)$ with $\beta\in(0,1)$, $u(c)=c^{1-\sigma}/(1-\sigma)$ for some $\sigma>0$, $\sigma\ne1$, or $u=\ln$ (the case $\sigma=1$), and taste shocks $\theta_t$ drawn i.i.d. across agents and dates from a finite set of at least two positive values, each with positive probability; $\theta_t$ is privately observed. Aggregate endowment is constant. An allocation maps reported histories to consumption; it is incentive compatible if truthful reporting is optimal. For a shadow discount factor $q\in(0,1)$ let $v(w)$ be the least cost $\mathbb{E}\sum_tq^tc_t$ of an incentive-compatible allocation that gives an agent the expected utility $w$. An allocation is efficient if it attains $v$ for every agent, with $q$ such that average consumption is constant.

**Theorem (after Atkeson and Lucas 1992).** In an efficient allocation let $w_t$ be an agent's utility entitlement at the start of date $t$, and let $x_t$ be the constant consumption that would give this utility, with $x_0>0$. Assume that consumption and promises are interior, that is, that the functions $g$ and $h$ in 2 are positive; for $\sigma\ge1$ this holds in any case, because zero consumption has the utility $-\infty$.

1. The process $(q/\beta)^tv'(w_t)$ is a nonnegative martingale, and $v'(w_t)=\mathbb{E}_{t-1}[1/u'(c_t)]/\mathbb{E}[\theta]$. This is the inverse Euler condition, adjusted for the shadow interest rate.
2. There are positive functions $g$ and $h$ with $c_t=x_tg(\theta_t)$ and $x_{t+1}=x_th(\theta_t)$; $\mathbb{E}[h(\theta)]=1$, and $h$ is not constant. So for given $x_0$ the variance of $\ln x_t$ is $t$ times the variance of $\ln h(\theta)$ and grows without bound, and the distribution of entitlements has no nondegenerate stationary limit. (For $\sigma<1$ the entitlement $w_t$ itself tends to $0$, and its distribution to the point mass at $0$.)
3. For almost every agent $x_t\to0$ and $c_t\to0$, although the averages over all agents are constant: a smaller and smaller part of the agents consumes almost the whole endowment.

**Remark.** The equations in 1 hold for other smooth $u$ too, and the martingale in 1 converges almost surely to a finite limit. What this says about $v'(w_t)$ itself depends on $q$. If $q>\beta$, then $v'(w_t)\to0$ almost surely. If $q<\beta$, the convergence of the martingale alone need not determine the limit of $v'(w_t)$. Here all cases occur: $v'(w_t)$ is a constant times $x_t^{\sigma}$, so $q/\beta=1/\mathbb{E}[h(\theta)^{\sigma}]$, which is greater than $1$ for $\sigma<1$, equal to $1$ for $\sigma=1$ and less than $1$ for $\sigma>1$. So 2 and 3 are proved from the policies and the shocks, not from the convergence of the martingale alone.

## Expansion

- Formulate the efficient problem recursively in promised utility. Adding a constant to $u(c_t)$ for all reports, or to all continuation promises, keeps incentive compatibility. Comparing the costs gives $\mathbb{E}[\theta]\,v'(w)=\mathbb{E}[1/u'(c)]$ and $\beta v'(w)=q\,\mathbb{E}[v'(w')]$, which is 1.
- Multiplying all consumption by one factor keeps incentive compatibility and the ranking of allocations. So the policies are proportional to $x$, and average consumption is constant iff $\mathbb{E}[h]=1$.
- If $h$ were constant, truthful reporting would force $g$ to be constant too, and $q=\beta$ by 1. Then give more utility $a(\theta)$ now for higher $\theta$ and less later, with constant total utility. To first order the cost changes by a negative multiple of the covariance of $a(\theta)$ and $\theta$, so the allocation was not efficient.
- By Jensen's inequality $\mathbb{E}[\ln h]<\ln\mathbb{E}[h]=0$, and $\ln x_t$ is a random walk with this drift. The law of large numbers gives 3.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Atkeson and Lucas (1992), On Efficient Distribution with Private Information, Review of Economic Studies 59(3), 427-453](https://doi.org/10.2307/2297858)
