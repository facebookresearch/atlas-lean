# Jehiel-Moldovanu impossibility of efficient design

Jehiel and Moldovanu showed that efficiency and incentive compatibility are generically incompatible when private information is multidimensional and values are interdependent: when an agent's signal switches the efficient choice between two alternatives and its private and social weights are not proportional across them, no Bayesian incentive-compatible mechanism is efficient.

**Setting.** There are $n\ge 2$ agents and a finite set $K$ of alternatives with $\lvert K\rvert\ge 2$. Agent $i$ privately observes a signal $s_i=(s^k_i)_{k\in K}$, one component per alternative, in a rectangle $S_i\subseteq\mathbb{R}^{K}$ with nonempty interior; signals are independent with continuous positive densities. Agent $j$'s value of alternative $k$ is

$$
v_j^k(s)=\sum_{i=1}^n a^k_{ij}\,s^k_i,
$$

with fixed coefficients $a^k_{ij}$ and quasilinear utility. A direct mechanism is efficient if it chooses an alternative maximizing $\sum_j v_j^k(s)$ for almost every $s$.

**Theorem (Jehiel and Moldovanu 2001).** Suppose there are an agent $i$, alternatives $k\ne l$ and an open set of signal profiles meeting the boundary between the regions where $k$ and where $l$ are uniquely efficient, along which $i$'s signal changes the efficient choice between $k$ and $l$. If the private and social weights of $i$'s signal are not proportional across $k$ and $l$, that is,

$$
a^k_{ii}\sum_{j=1}^n a^l_{ij}\ne a^l_{ii}\sum_{j=1}^n a^k_{ij},
$$

then no Bayesian incentive-compatible mechanism is efficient. For coefficient choices admitting such a switching boundary, the displayed proportionality is an exceptional restriction. The result does not rule out efficient implementation on domains where one alternative always maximizes welfare.

## Depends on

None.

## Proof depends on

None.

## Expansion

- Incentive compatibility with multidimensional signals requires the interim expected utility of agent $i$ to be a convex potential whose gradient is $i$'s interim marginal value, so the cross-partial derivatives of that gradient, taken as distributions where the interim allocation jumps, must be symmetric.
- Efficiency fixes the allocation through total welfare, whose dependence on the component $s^k_i$ carries the social coefficient $\sum_j a^k_{ij}$, while $i$'s own utility weights it by $a^k_{ii}$, so the interim marginal value is $a^k_{ii}$ times the interim probability of $k$.
- Along the switching boundary between $k$ and $l$, symmetry of the cross-partials holds only if social and private weights are proportional across $k$ and $l$; the stated inequality violates this, contradicting incentive compatibility.

## Sources

- [Jehiel and Moldovanu, Efficient Design with Interdependent Valuations, Econometrica 69 (2001), 1237-1259](https://doi.org/10.1111/1468-0262.00240)
