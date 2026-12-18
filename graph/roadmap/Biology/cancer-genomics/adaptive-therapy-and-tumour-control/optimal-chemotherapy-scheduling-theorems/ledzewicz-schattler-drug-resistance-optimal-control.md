# Ledzewicz-Schattler theorem on optimal chemotherapy schedules with drug resistance

In chemotherapy models where drug resistance develops through mutation and gene amplification, optimal dosing that balances final tumour size against toxicity is bang-bang: singular controls are not optimal.

Consider the multi-compartment linear model of Kimmel and Świerniak with sensitive and resistant cell compartments $N(t) \in \mathbb{R}^n_{\ge 0}$, $\dot N = (A + uB)N$, where the matrices $A, B$ encode cell-cycle transitions, mutation and gene amplification as in the source, with control $u(t) \in [0, 1]$ measurable, fixed horizon $T > 0$ and objective $J(u) = r^{\top}N(T) + \int_0^T u\,dt$ with positive weights $r$.

**Theorem (Ledzewicz–Schättler 2006).** Under the hypotheses above optimal controls exist and are bang-bang,

$$
u^*(t) \in \{0, 1\} \ \text{ for almost every } t \in [0, T] ,
$$

with finitely many switchings: singular arcs violate the Legendre–Clebsch condition, so optimal protocols alternate full-dose and rest periods.

## Depends on

None.

## Proof depends on

- [Pontryagin maximum principle for fixed-time optimal control](../../../../Physics/classical-mechanics/flight-and-spaceflight/convex-trajectory-optimization-and-guidance/pontryagin-maximum-principle-for-fixed-time-optimal-control.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Resistance model with sensitive and resistant compartments under control
2. Maximum principle and switching-function structure
3. Exclusion of singular controls and bang-bang optimality

## Sources

- [U. Ledzewicz and H. Schattler, *Drug resistance in cancer chemotherapy as an optimal control problem*, Discrete Contin. Dyn. Syst. Ser. B 6 (2006), 129-150](https://doi.org/10.3934/dcdsb.2006.6.129)
