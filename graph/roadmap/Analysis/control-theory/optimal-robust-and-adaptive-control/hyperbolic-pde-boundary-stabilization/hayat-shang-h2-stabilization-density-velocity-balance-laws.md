# Hayat–Shang H² exponential stabilization for 2×2 density–velocity balance laws

For nonlinear $2 \times 2$ physical density–velocity balance laws with friction and source terms (such as the Saint-Venant and isentropic Euler equations in canals and pipes), Hayat and Shang establish local exponential stabilization in $H^2(0, L)$ by simple local boundary feedbacks depending only on boundary target values under a structural source-term condition.

Consider a $2 \times 2$ nonlinear density–velocity balance law on $(0, L) \times (0, \infty)$ (encompassing the 1D Saint-Venant shallow-water equations with bed slope and friction and 1D isentropic Euler pipe flow) linearized around a non-constant $C^2$ steady state having one positive and one negative characteristic speed $\lambda_1(x) > 0 > -\lambda_2(x)$ and a friction/source coupling matrix $M(x)$. Hayat and Shang (2021, Theorem 1.1) show that under a structural sign and growth condition on the source term, simple static local boundary feedback laws depending only on the measured boundary states (without requiring full-state spatial observations) achieve local exponential stabilization of the steady state in $H^2((0, L); \mathbb{R}^2)$ via a strict quadratic Lyapunov functional with spatially adapted weights, even for arbitrarily long domains $L > 0$.

## Depends on

- [Bastin–Coron spatially weighted Lyapunov stability for nonuniform 2×2 balance laws](bastin-coron-nonuniform-2x2-balance-law-lyapunov.md)
- [Coron–Bastin–d'Andréa-Novel H² exponential stabilization of quasilinear hyperbolic systems](dissipative-boundary-condition-h2-stabilization-quasilinear.md)

## Proof depends on

- [Bastin–Coron spatially weighted Lyapunov stability for nonuniform 2×2 balance laws](bastin-coron-nonuniform-2x2-balance-law-lyapunov.md)
- [Coron–Bastin–d'Andréa-Novel H² exponential stabilization of quasilinear hyperbolic systems](dissipative-boundary-condition-h2-stabilization-quasilinear.md)

## Expansion

A full expansion should split this node into: (1) the exact class of $2 \times 2$ nonlinear density–velocity balance laws and the explicit source-term sign/structural hypotheses of Hayat–Shang (2021), Section 1.1; (2) construction of the spatially adapted quadratic $H^2$ Lyapunov functional handling arbitrary domain length $L > 0$; (3) explicit admissible local boundary feedback gain ranges depending only on boundary measurements; and (4) concrete specializations to subcritical Saint-Venant canals with friction and slope and to isentropic Euler pipe flow (Hayat–Shang 2021, Section 1.2).

## Sources

- [A. Hayat and P. Shang, Exponential stability of density-velocity systems with boundary conditions and source term for the $H^2$ norm, *J. Math. Pures Appl.* 153 (2021), 187–212](https://doi.org/10.1016/j.matpur.2021.07.001), Section 1, Theorems 1.1 and 1.2.
- [A. Hayat, Boundary stabilization of 1D hyperbolic systems, *Annu. Rev. Control* 52 (2021), 222–242](https://doi.org/10.1016/j.arcontrol.2021.10.009), Section 4.
