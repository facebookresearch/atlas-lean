# Ledzewicz-Schattler theorem on optimality of bang-bang controls in a two-compartment cell-cycle chemotherapy model

For a two-compartment cell-cycle model of chemotherapy that kills cells at division, singular controls are not optimal and optimal dosing schedules are bang-bang with finitely many switches.

Let $a_1, a_2 > 0$, $T > 0$ and $r = (r_1, r_2)$ with $r_1, r_2 > 0$. The cell numbers $N = (N_1, N_2)$ in the $G_0/G_1$ and $S/G_2/M$ compartments obey $\dot N_1 = -a_1N_1 + 2(1 - u)a_2N_2$, $\dot N_2 = a_1N_1 - a_2N_2$, $N(0) = N^0 > 0$, with Lebesgue measurable control $u(t) \in [0, 1]$ (drug effect at division). Minimize $J(u) = r^{\top}N(T) + \int_0^T u(t)\,dt$.

**Theorem (Ledzewicz–Schättler 2002).** Under the hypotheses above optimal controls exist, and every optimal control is bang-bang: there are finitely many switching times $0 < t_1 < \dots < t_k < T$ such that

$$
u^*(t) \in \{0, 1\} \ \text{ for almost every } t \in [0, T], \qquad u^* \text{ constant on each } (t_i, t_{i+1}) ,
$$

because singular arcs violate the Legendre–Clebsch condition. Second-order sufficient conditions, verified by a field-of-extremals construction, give strong local optimality of the bang-bang extremals.

## Depends on

None.

## Proof depends on

- [Pontryagin maximum principle for fixed-time optimal control](../../../../Physics/classical-mechanics/flight-and-spaceflight/convex-trajectory-optimization-and-guidance/pontryagin-maximum-principle-for-fixed-time-optimal-control.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Two-compartment linear control system and the Pontryagin maximum principle
2. Switching function and non-optimality of singular arcs
3. Second-order sufficient conditions for bang-bang extremals

## Sources

- [U. Ledzewicz and H. Schattler, *Optimal Bang-Bang Controls for a Two-Compartment Model in Cancer Chemotherapy*, J. Optim. Theory Appl. 114 (2002), 609-637](https://doi.org/10.1023/A:1016027113579)
