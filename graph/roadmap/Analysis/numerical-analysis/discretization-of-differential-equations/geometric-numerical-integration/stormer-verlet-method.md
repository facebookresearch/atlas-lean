# Störmer–Verlet method

Let $E$ be a real vector space and $f : E \to E$ any map, and consider the second-order system $\ddot q = f(q)$, written as $\dot q = v$, $\dot v = f(q)$. For a step $h \in \mathbb{R}$ (zero and negative steps included), the *Störmer–Verlet method* is the one-step map $\Phi_h : (q_n, v_n) \mapsto (q_{n+1}, v_{n+1})$ of $E \times E$ given by

$$v_{n+1/2} = v_n + \tfrac{h}{2} f(q_n), \qquad q_{n+1} = q_n + h\, v_{n+1/2}, \qquad v_{n+1} = v_{n+1/2} + \tfrac{h}{2} f(q_{n+1}).$$

See also: [Störmer recurrence along a numerical trajectory](stormer-verlet-trajectory-position-recur.md), for the two-step recurrence of the positions; [Staggered form of consecutive Verlet steps](staggered-leapfrog-eq-stormer-verlet.md), for the staggered leapfrog form; and [Momentum change for a positive definite mass matrix](stormer-verlet-momentum-eq-of-pos-def.md), for the momentum form.

## Sources

- E. Hairer, C. Lubich and G. Wanner, Geometric numerical integration illustrated by the Störmer–Verlet method, *Acta Numerica* 12 (2003) 399–450, author version in the HAL open archive (hal-04957214v1), Section 1.1, the two-step formulation (1.2); Section 1.2, the one-step formulation (1.5), variant (A), and the staggered form (1.7); Section 1.3 on the names Störmer, Verlet and leapfrog; Section 2.2, the Hamiltonian (2.8) and the reduction of (2.10) to (1.5) with $p_n = M v_n$. <https://hal.science/hal-04957214>
