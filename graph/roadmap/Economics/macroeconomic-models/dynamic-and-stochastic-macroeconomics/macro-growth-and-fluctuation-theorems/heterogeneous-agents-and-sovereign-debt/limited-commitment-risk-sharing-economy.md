# Limited-commitment risk-sharing economy

A limited-commitment risk-sharing economy is an endowment economy with idiosyncratic risk in which any agent may walk away to permanent autarky at any history, so admissible allocations must give every agent at least its autarky value after every history.

**Setting.** There are agents $i\in\{1,\dots,N\}$, $N\ge2$, and an exogenous Markov state $s_t$ on a finite set $S$ with transition probabilities $\Pi(s,s')$ and initial state $s_0$; $s^t=(s_0,\dots,s_t)$ denotes a history. There is one perishable good with endowments $y_i(s)>0$ and aggregate $Y(s)=\sum_i y_i(s)$. Each agent has utility $\mathbb{E}_0\sum_{t\ge0}\beta^t u_i(c_{it})$ with $\beta\in(0,1)$ and $u_i$ continuous, strictly increasing and strictly concave on $[0,\infty)$.

**Definition (Participation-constrained allocations).** An allocation $c=(c_i(s^t))$, $c_i(s^t)\ge0$, is feasible if $\sum_i c_i(s^t)\le Y(s_t)$ at every history. The autarky value is $V_i^{A}(s)=\mathbb{E}[\sum_{k\ge0}\beta^k u_i(y_i(s_{t+k}))\mid s_t=s]$. The allocation satisfies the participation constraints if the following inequality holds for every agent and every feasible history from $s_0$ (every transition in that history has positive probability), using the Markov continuation law from $s_t$:

$$
\sum_{k=0}^{\infty}\beta^{k}\,\mathbb{E}\left[u_i\big(c_i(s^{t+k})\big)\,\middle|\,s^t\right]\ge V_i^{A}(s_t).
$$

An allocation is constrained efficient if it is feasible, satisfies the participation constraints, and no other such allocation is weakly preferred by all agents at date $0$ and strictly by one. Default means permanent exclusion from all future trade.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Kocherlakota (1996), Implications of Efficient Risk Sharing without Commitment, Review of Economic Studies 63(4), 595-609](https://doi.org/10.2307/2297795)
- [Kehoe and Levine (1993), Debt-Constrained Asset Markets, Review of Economic Studies 60(4), 865-888](https://doi.org/10.2307/2298103)
