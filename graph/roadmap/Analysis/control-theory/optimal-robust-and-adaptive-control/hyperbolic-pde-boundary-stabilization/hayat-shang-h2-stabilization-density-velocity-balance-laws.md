# Hayat–Shang H² exponential stabilization for 2×2 density–velocity balance laws

For nonlinear $2 \times 2$ physical density–velocity balance laws with friction and source terms (such as the Saint-Venant and isentropic Euler equations in canals and pipes), Hayat and Shang establish local exponential stabilization in $H^2(0, L)$ by simple local boundary feedbacks depending only on boundary target values under a structural source-term condition.

Consider a $2 \times 2$ nonlinear density–velocity balance law on $(0, L) \times (0, \infty)$ (encompassing the 1D Saint-Venant shallow-water equations with bed slope and friction and 1D isentropic Euler pipe flow) linearized around a non-constant $C^2$ steady state having one positive and one negative characteristic speed $\lambda_1(x) > 0 > -\lambda_2(x)$ and a friction/source coupling matrix $M(x)$. Hayat and Shang (2021, Theorem 1.1) show that under a structural sign and growth condition on the source term, simple static local boundary feedback laws depending only on the measured boundary states (without requiring full-state spatial observations) achieve local exponential stabilization of the steady state in $H^2((0, L); \mathbb{R}^2)$ via a strict quadratic Lyapunov functional with spatially adapted weights, even for arbitrarily long domains $L > 0$.

## Depends on


- [Bastin–Coron spatially weighted Lyapunov stability for nonuniform 2×2 balance laws](bastin-coron-nonuniform-2x2-balance-law-lyapunov.md)
- [Coron–Bastin–d'Andréa-Novel H² exponential stabilization of quasilinear hyperbolic systems](dissipative-boundary-condition-h2-stabilization-quasilinear.md)
- [Subcritical density–velocity balance laws and the Hayat–Shang source condition](hayat-shang-subcritical-source-condition.md)
- [Hayat–Shang gain ranges for local feedback at both ends](hayat-shang-two-end-feedback-gains.md)

## Proof depends on


- [Bastin–Coron spatially weighted Lyapunov stability for nonuniform 2×2 balance laws](bastin-coron-nonuniform-2x2-balance-law-lyapunov.md)
- [Coron–Bastin–d'Andréa-Novel H² exponential stabilization of quasilinear hyperbolic systems](dissipative-boundary-condition-h2-stabilization-quasilinear.md)
- [Exact Riccati solution for subcritical density–velocity flows](hayat-shang-riccati-weight-identity.md)

## Expansion

1. The [subcritical model and source condition](hayat-shang-subcritical-source-condition.md) specify the equations and the pointwise source inequality used in Theorem 2.1.
2. The [Riccati identity](hayat-shang-riccati-weight-identity.md) gives a positive solution across any finite interval on which the subcritical steady profile exists. The remaining construction must turn it into spatial weights with strict interior dissipation and controlled boundary flux, then prove equivalence of the quadratic energy to the squared $H^2$ perturbation norm and close the decay estimate for the nonlinear problem with compatible initial data.
3. The [two-end gain condition](hayat-shang-two-end-feedback-gains.md) records the ranges in equations (2.13)–(2.16) for both moving and resting profiles. The proof that these ranges give the required boundary dissipation with the constructed weights belongs to the Lyapunov argument.
4. The [Saint-Venant model](saint-venant-equations-with-slope-and-friction.md) supplies the canal equations, and the [Euler source check](hayat-shang-euler-pipe-source-sign.md) gives the density–velocity reduction and verifies the source inequality for positive pipe velocity. The canal-specific potential and source in Section 2.3, with the check under increasing-in-velocity and decreasing-in-area friction, still need to be isolated. The full $H^2$ stabilization specializations must give the resulting local feedback ranges and decay for subcritical canals and positive-flow isentropic pipes; the pipe source check does not cover rest flow.

## Sources


- [A. Hayat and P. Shang, Exponential stability of density-velocity systems with boundary conditions and source term for the $H^2$ norm, *J. Math. Pures Appl.* 153 (2021), 187–212](https://doi.org/10.1016/j.matpur.2021.07.001), Section 1, Theorems 1.1 and 1.2.
- [A. Hayat, Boundary stabilization of 1D hyperbolic systems, *Annu. Rev. Control* 52 (2021), 222–242](https://doi.org/10.1016/j.arcontrol.2021.10.009), Section 4.
- A. Hayat and P. Shang, Exponential stability of density-velocity systems with boundary conditions and source term for the $H^2$ norm, J. Math. Pures Appl. 153 (2021), 187–212, doi:10.1016/j.matpur.2021.07.001, HAL hal-02190778v2, Theorem 2.1, Section 2.3, Section 3, and Appendix B.

