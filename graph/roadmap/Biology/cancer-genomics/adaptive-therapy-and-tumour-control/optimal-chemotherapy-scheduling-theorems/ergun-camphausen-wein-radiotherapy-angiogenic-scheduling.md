# Ergun-Camphausen-Wein theorem on optimal scheduling of radiotherapy and angiogenic inhibitors

For the Hahnfeldt tumour–vasculature model combined with radiotherapy and an angiogenic inhibitor under dose limits, the optimal inhibitor schedule keeps the vascular support ratio constant during treatment, and the radiation schedule is computable from a convex problem.

Let tumour volume $p$ and vascular capacity $q$ follow the Hahnfeldt dynamics with an angiogenic inhibitor dose $u(t) \ge 0$ (total $\int u \le A$) and radiation doses $d_1, \dots, d_n \ge 0$ in fractions killing tumour cells by the linear–quadratic survival factor $e^{-\alpha d_i - \beta d_i^2}$, with total biologically effective dose bounded as in the source. Minimize the tumour volume at the end of treatment.

**Theorem (Ergun–Camphausen–Wein 2003).** Under the hypotheses above the scheduling problem has an optimal solution, and in the reformulation of the source it is convex, so that the optimal inhibitor policy maintains a constant ratio

$$
\frac{p(t)}{q(t)} = \text{const} \qquad \text{while the inhibitor is administered} ,
$$

and the optimal radiation doses are determined by the first-order conditions of the convex problem; delivering the inhibitor early, at the level holding the vascular support ratio fixed, and concentrating radiation accordingly is optimal.

## Depends on

None.

## Proof depends on

- [Pontryagin maximum principle for fixed-time optimal control](../../../../Physics/classical-mechanics/flight-and-spaceflight/convex-trajectory-optimization-and-guidance/pontryagin-maximum-principle-for-fixed-time-optimal-control.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Tumour–vasculature model with radiation and anti-angiogenic dosing
2. Convex reformulation of the scheduling problem
3. Structure of the optimal inhibitor and radiation schedules

## Sources

- [A. Ergun, K. Camphausen and L. M. Wein, *Optimal Scheduling of Radiotherapy and Angiogenic Inhibitors*, Bull. Math. Biol. 65 (2003), 407-424](https://doi.org/10.1016/s0092-8240(03)00006-5)
