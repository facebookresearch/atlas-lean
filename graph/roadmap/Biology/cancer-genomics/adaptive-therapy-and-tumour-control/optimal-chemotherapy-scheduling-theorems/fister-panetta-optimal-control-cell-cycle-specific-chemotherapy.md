# Fister-Panetta theorem on optimal control for cell-cycle-specific cancer chemotherapy

For a cell-cycle-specific chemotherapy model of cycling and resting bone-marrow cells with drug strength $s$, the objective rewarding marrow mass and penalizing doses below the maximal one by $b(1-u)^2/2$ has an optimal control given by a projected adjoint formula, unique for short horizons.

Let $T, a, b, s > 0$. The cycling and resting bone-marrow cell numbers $P, Q \ge 0$ solve $\dot P = \alpha_{11}P + \alpha_{12}Q - s\,u(t)P$, $\dot Q = \alpha_{21}P - \alpha_{22}Q$ with constants $\alpha_{11} \in \mathbb{R}$, $\alpha_{12}, \alpha_{21} \ge 0$, $\alpha_{22} > 0$ and $P(0), Q(0) > 0$, where the measurable control $u(t) \in [0, 1]$ is the fraction of the maximal dose, acting on cycling cells with strength $s$. The objective to be maximized is $J(u) = \int_0^T \left( a\,(P(t) + Q(t)) - \tfrac{b}{2}(1 - u(t))^2 \right) dt$.

**Theorem (Fister–Panetta 2000).** Under the hypotheses above an optimal control $u^*$ exists. Let $\lambda_P, \lambda_Q$ solve $-\dot\lambda_P = a + (\alpha_{11} - su^*)\lambda_P + \alpha_{21}\lambda_Q$, $-\dot\lambda_Q = a + \alpha_{12}\lambda_P - \alpha_{22}\lambda_Q$ with $\lambda_P(T) = \lambda_Q(T) = 0$, along the optimal state $(P, Q)$. Then for almost every $t \in [0, T]$

$$
u^*(t) = \min\left( 1, \max\left( 0, \ 1 - \frac{s\,\lambda_P(t)\,P(t)}{b} \right) \right),
$$

and the optimality system formed by the state equations, the adjoint equations and this formula has a unique solution when $T$ is sufficiently small, so $u^*$ is then unique. The formula maximizes the concave Hamiltonian in $u$, whose derivative is $b(1 - u) - s\lambda_PP$. Reversing time, the adjoint system is cooperative with positive source $a$, so $\lambda_P \ge 0$ and $u^* \le 1$; the penalty prevents the trivial schedule $u \equiv 0$.

## Depends on

None.

## Proof depends on

- [Pontryagin maximum principle for fixed-time optimal control](../../../../Physics/classical-mechanics/flight-and-spaceflight/convex-trajectory-optimization-and-guidance/pontryagin-maximum-principle-for-fixed-time-optimal-control.md)
- [Gronwall inequality in integral form](../../../../Analysis/ordinary-differential-equations/gronwall-inequality/gronwall-inequality-integral-form.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Cell-cycle-specific compartmental model with drug strength and the objective functional
2. Existence of an optimal control by weak compactness of the controls and concavity in the control
3. Pontryagin characterization, sign of the adjoint and uniqueness of the optimality system for small horizons

## Sources

- [K. R. Fister and J. C. Panetta, *Optimal Control Applied to Cell-Cycle-Specific Cancer Chemotherapy*, SIAM J. Appl. Math. 60 (2000), 1059-1072](https://doi.org/10.1137/S0036139998338509)
