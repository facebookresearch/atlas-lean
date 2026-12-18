# de Pillis-Radunskaya theorem on optimal chemotherapy for a tumour model with immune resistance

A four-population model of normal, tumour and immune cells with chemotherapy is bistable without treatment, and bang-bang optimal schedules can steer the state into the tumour-free basin where standard pulsed therapy fails.

Let normal cells $N$, tumour cells $T$, immune cells $I$ and drug $u$ satisfy $\dot N = r_2N(1 - b_2N) - c_4TN - a_3(1 - e^{-u})N$, $\dot T = r_1T(1 - b_1T) - c_2IT - c_3TN - a_2(1 - e^{-u})T$, $\dot I = s + \frac{\rho IT}{\alpha + T} - c_1IT - d_1I - a_1(1 - e^{-u})I$, $\dot u = v(t) - d_2u$, with positive parameters and drug infusion $v(t) \in [0, v_{\max}]$ measurable, as in the source.

**Theorem (de Pillis–Radunskaya 2001).** Under the hypotheses above the untreated system ($v \equiv 0$) has, for the parameter values of the source, both a stable tumour-free equilibrium and a stable high-tumour equilibrium; for the problem of minimizing $\int_0^T T(t)\,dt$ subject to $N(t) \ge N_{\min}$ and bounded total drug, optimal controls exist and satisfy

$$
v^*(t) \in \{0, v_{\max}\} \ \text{ for almost every } t ,
$$

and suitable bang-bang schedules move the state into the basin of attraction of the tumour-free equilibrium, where traditional periodic pulsed schedules with the same total dose fail.

## Depends on

None.

## Proof depends on

- [Pontryagin maximum principle for fixed-time optimal control](../../../../Physics/classical-mechanics/flight-and-spaceflight/convex-trajectory-optimization-and-guidance/pontryagin-maximum-principle-for-fixed-time-optimal-control.md)
- [Routh–Hurwitz: a real 2 × 2 matrix is Hurwitz iff tr M < 0 < det M](../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/is-hurwitz-iff-trace-neg-and-det-pos.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Normal–tumour–immune–drug model, equilibria and basins of attraction
2. Optimal control formulation, existence and the maximum principle
3. Bang-bang structure and steering into the tumour-free basin

## Sources

- [L. G. de Pillis and A. Radunskaya, *A Mathematical Tumor Model with Immune Resistance and Drug Therapy: An Optimal Control Approach*, J. Theor. Med. 3 (2001), 79-100](https://doi.org/10.1080/10273660108833067)
