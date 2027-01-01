# Kocherlakota efficient risk sharing without commitment

In a two-agent endowment economy with participation constraints, constrained-efficient allocations keep relative marginal utilities constant until a constraint binds and then move them minimally; full risk sharing is sustainable exactly when agents are patient enough.

**Setting.** Take the [Limited-commitment risk-sharing economy](limited-commitment-risk-sharing-economy.md) with $N=2$, identical utility $u$ that is differentiable on $(0,\infty)$ with $u'(0^+)=\infty$, and i.i.d. states $s_t$ with $\Pi(s,s')=\pi(s')>0$. Constant aggregate endowment is not required. Let $x_t=u'(c_{1t})/u'(c_{2t})$ be the ratio of marginal utilities, for allocations with positive consumption. Assume the first-best set contains an allocation each agent strictly prefers ex ante to autarky.

**Theorem (Kocherlakota 1996).**

1. For each state $s$ there are bounds $0<\underline x(s)\le\bar x(s)<\infty$ such that, in any constrained-efficient allocation with a given initial ratio $x_{-1}$, $x_t=\min\{\max\{x_{t-1},\underline x(s_t)\},\bar x(s_t)\}$.
2. Consequently $c_{1t}$ depends on the current state and on the past only through $x_{t-1}$; it is constant across histories with the same current state exactly when the clipping map sends all reachable incoming ratios in that state to the same value. A binding participation constraint need not change the ratio.
3. There is $\beta^*\in(0,1)$ such that a full-risk-sharing allocation ($x_t$ constant) satisfies all participation constraints iff $\beta\ge\beta^*$.

## Expansion

- Write the planner's problem recursively in promised utility, with participation constraints as lower bounds on continuation values.
- First-order conditions show the ratio of multipliers updates only when a constraint binds, giving the truncation rule with state-specific bounds.
- For a first-best split, that is, state-contingent consumption $c_i(s)$ with a constant ratio of marginal utilities, the participation constraint in state $s$ is $u(c_i(s))-u(y_i(s))+\tfrac{\beta}{1-\beta}(\mathbb{E}u(c_i)-\mathbb{E}u(y_i))\ge0$, increasing in $\beta$ for a split with positive expected gain, giving the threshold.

## Depends on

- [Limited-commitment risk-sharing economy](limited-commitment-risk-sharing-economy.md)

## Proof depends on

- [Limited-commitment risk-sharing economy](limited-commitment-risk-sharing-economy.md)

## Sources

- [Kocherlakota (1996), Implications of Efficient Risk Sharing without Commitment, Review of Economic Studies 63(4), 595-609](https://doi.org/10.2307/2297795)
