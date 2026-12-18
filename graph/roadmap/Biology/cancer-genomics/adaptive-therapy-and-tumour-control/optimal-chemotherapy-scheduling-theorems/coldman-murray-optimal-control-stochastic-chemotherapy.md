# Coldman-Murray theorem on optimal control for a stochastic model of cancer chemotherapy

For a stochastic birth–death model of sensitive and resistant tumour cells under chemotherapy, the probability of cure is explicit, and schedules maximizing it under toxicity constraints are intensive early.

Let sensitive and resistant cells evolve as a two-type linear birth–death process with birth rate $\lambda > 0$, natural death rate $\mu \ge 0$, mutation from sensitive to resistant at rate $\alpha \lambda$ per division, and drug-induced death rate $\kappa u(t)$ for sensitive cells, where $u(t) \in [0, u_{\max}]$ is measurable with a cumulative toxicity constraint, starting from $N_0$ sensitive cells. Cure at time $T$ means no tumour cells remain.

**Theorem (Coldman–Murray 2000).** Under the hypotheses above the cure probability $P_{\mathrm{cure}}(u)$ is an explicit functional of the dose history obtained from the generating functions of the process, and under the conditions of the source the optimal schedule satisfies

$$
P_{\mathrm{cure}}(u^*) = \max_{u} P_{\mathrm{cure}}(u), \qquad u^*(t) = u_{\max} \ \text{ on an initial interval } [0, t_1] ,
$$

so treatment should be as intensive as possible as early as possible when resistance arises by spontaneous mutation, with explicit criteria for subsequent dose reduction.

## Depends on

None.

## Proof depends on

- [Kendall's law of the linear birth–death process](../../../../Probability/branching-processes/linear-birth-death-process/prob.md)
- [Pontryagin maximum principle for fixed-time optimal control](../../../../Physics/classical-mechanics/flight-and-spaceflight/convex-trajectory-optimization-and-guidance/pontryagin-maximum-principle-for-fixed-time-optimal-control.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Stochastic model of sensitive and resistant cells with mutation under therapy
2. Cure probability via generating functions of the birth–death process
3. Optimal control of the cure probability and the early-intensive structure

## Sources

- [A. J. Coldman and J. M. Murray, *Optimal control for a stochastic model of cancer chemotherapy*, Math. Biosci. 168 (2000), 187-200](https://doi.org/10.1016/s0025-5564(00)00045-6)
