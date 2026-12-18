# Ledzewicz-Schattler theorem on the optimal synthesis for anti-angiogenic therapy in the Hahnfeldt model

For the Hahnfeldt tumour–vasculature model with a limited anti-angiogenic budget, the dose minimizing tumour volume follows a full-dose arc, then a singular arc given by an explicit feedback, then a final full or zero dose arc.

Let $\xi, b, d, G, a, A > 0$ and $\mu \ge 0$. Tumour volume $p$ and carrying capacity $q$ obey $\dot p = -\xi p\ln(p/q)$, $\dot q = bp - (\mu + dp^{2/3})q - Guq$, with measurable control $u(t) \in [0, a]$ and the budget $\int_0^T u(t)\,dt \le A$, free terminal time $T$, and initial data $p(0), q(0) > 0$. The problem is to minimize $p(T)$.

**Theorem (Ledzewicz–Schättler 2007).** Under the hypotheses above optimal controls exist and, for initial conditions in the region treated in the source, are concatenations of the form $a\,s\,0$ or $a\,s\,a$: a full-dose arc, a singular arc and a final arc, where on the singular arc

$$
u(t) = \psi\big( p(t), q(t) \big) \qquad \text{on the singular arc} ,
$$

where $\psi$ is an explicit algebraic feedback function of $(p, q)$ computed from Lie brackets of the drift and control vector fields in the source; the singular arc is of order one and satisfies the strengthened Legendre–Clebsch condition, so the synthesis is regular and optimal.

## Depends on

None.

## Proof depends on

- [Pontryagin maximum principle for fixed-time optimal control](../../../../Physics/classical-mechanics/flight-and-spaceflight/convex-trajectory-optimization-and-guidance/pontryagin-maximum-principle-for-fixed-time-optimal-control.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Hahnfeldt tumour–vasculature ODE control problem with an isoperimetric constraint
2. Maximum principle, Lie-bracket computation of singular controls and the Legendre–Clebsch condition
3. Construction of the optimal bang–singular–bang synthesis

## Sources

- [U. Ledzewicz and H. Schattler, *AntiAngiogenic Therapy in Cancer Treatment as an Optimal Control Problem*, SIAM J. Control Optim. 46 (2007), 1052-1079](https://doi.org/10.1137/060665294)
