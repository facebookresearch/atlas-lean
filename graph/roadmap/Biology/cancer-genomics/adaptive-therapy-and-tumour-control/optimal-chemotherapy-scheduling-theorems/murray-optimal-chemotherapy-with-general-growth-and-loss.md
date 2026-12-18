# Murray's theorem on optimal control for a cancer chemotherapy problem with general growth and loss functions

For tumour and normal cells with general growth laws and drug-induced loss under a cumulative toxicity constraint, the dose minimizing final tumour burden is bang-bang with at most one switch, whose direction depends on the growth law.

Let tumour size $x$ and normal-cell size $y$ evolve by $\dot x = f(x) - g(x)u$, $\dot y = h(y) - k(y)u$ with smooth growth functions $f, h$ and loss functions $g, k$, drug dose $u(t) \in [0, u_{\max}]$ measurable, horizon $T > 0$, and constraint $y(t) \ge y_{\min}$ or a cumulative toxicity bound $\int_0^T u\,dt \le D$ as in the source. Minimize $x(T)$.

**Theorem (Murray 1990).** Under the hypotheses above and the monotonicity and concavity conditions of the source on $f$ and $g$ (covering Gompertz growth with log-kill), optimal controls are bang-bang with at most one switch:

$$
u^*(t) = u_{\max}\,\mathbf{1}_{[t_s, T]}(t) \quad \text{or} \quad u^*(t) = u_{\max}\,\mathbf{1}_{[0, t_s]}(t) ,
$$

where the direction of the switch is decided by the sign of an explicit expression in $f$, $g$ and their derivatives along the optimal trajectory, and conditions are given under which singular controls are not optimal.

## Depends on

None.

## Proof depends on

- [Pontryagin maximum principle for fixed-time optimal control](../../../../Physics/classical-mechanics/flight-and-spaceflight/convex-trajectory-optimization-and-guidance/pontryagin-maximum-principle-for-fixed-time-optimal-control.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Two-population chemotherapy model with general growth and loss functions
2. Pontryagin principle and analysis of the switching function
3. Single-switch structure and its dependence on the growth law

## Sources

- [J. M. Murray, *Optimal control for a cancer chemotheraphy problem with general growth and loss functions*, Math. Biosci. 98 (1990), 273-287](https://doi.org/10.1016/0025-5564(90)90129-m)
