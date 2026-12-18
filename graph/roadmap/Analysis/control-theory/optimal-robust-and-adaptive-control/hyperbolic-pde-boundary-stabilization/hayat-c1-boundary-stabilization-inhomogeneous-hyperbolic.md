# Hayat C¹ boundary stabilization of 1D nonlinear inhomogeneous hyperbolic systems

For 1D nonlinear inhomogeneous hyperbolic balance laws with spatially varying speeds and source terms around non-constant steady states, Hayat's weighted $L^p$ Lyapunov framework yields local exponential stabilization in the $C^1([0, L])$ norm under explicit boundary and source dissipation inequalities.

Consider a 1D nonlinear inhomogeneous strictly hyperbolic system on $(0, L) \times (0, \infty)$ written in perturbation variables $u = (u_+, u_-) : [0, L] \times [0, \infty) \to \mathbb{R}^m \times \mathbb{R}^p$ around a $C^2$ steady state,

$$
\partial_t u + \Lambda(x, u)\, \partial_x u = F(x, u), \qquad F(x, 0) = 0,
$$

with $C^2$ diagonal speed matrix $\Lambda(x, u) = \operatorname{diag}(\Lambda_+(x, u), -\Lambda_-(x, u))$ ($\Lambda_\pm(x, 0) > 0$) and $C^2$ boundary feedback $(u_+(0, t), u_-(L, t))^\top = G(u_+(L, t), u_-(0, t))^\top$, $G(0) = 0$. Hayat (2019, Theorems 1.1–1.2) establishes explicit sufficient conditions on the linearized boundary matrix $K = DG(0)$, the linearized source matrix $M(x) = \partial_u F(x, 0)$, and spatially varying positive weights ensuring uniform exponential decay of weighted $L^q$ norms of $u$ and $\partial_t u$ as $q \to \infty$, yielding local exponential stability in $C^1([0, L]; \mathbb{R}^n)$.

## Depends on

- [Bastin–Coron spatially weighted Lyapunov stability for nonuniform 2×2 balance laws](bastin-coron-nonuniform-2x2-balance-law-lyapunov.md)
- [Coron–Bastin C¹ exponential stabilization and sharp gap between ρ∞ and ρ₁](c1-dissipative-condition-vs-l2-condition.md)

## Proof depends on

- [Bastin–Coron spatially weighted Lyapunov stability for nonuniform 2×2 balance laws](bastin-coron-nonuniform-2x2-balance-law-lyapunov.md)
- [Coron–Bastin C¹ exponential stabilization and sharp gap between ρ∞ and ρ₁](c1-dissipative-condition-vs-l2-condition.md)

## Expansion

A full expansion should split this node into: (1) the exact explicit weighted boundary contraction inequality on $K = DG(0)$ and the explicit pointwise row-dominance differential inequality on $M(x)$ and positive weights $P_i(x)$ from Hayat (2019), Section 1, Condition (C) and Theorem 1.1; (2) uniform-in-$q$ exponential decay estimates for the weighted $L^q$ Lyapunov functionals of $u$ and $\partial_t u$ for all sufficiently large even integers $q$; (3) passage to the $q \to \infty$ limit to control $\|u(\cdot, t)\|_{C^1([0, L])}$ without $H^2$ regularity; and (4) the specialized explicit feedback criteria for $2 \times 2$ inhomogeneous systems (Hayat 2019, Theorem 1.2).

## Sources

- [A. Hayat, Boundary stability of 1-D nonlinear inhomogeneous hyperbolic systems for the $C^1$ norm, *SIAM J. Control Optim.* 57 (2019), 3603–3638](https://doi.org/10.1137/17M1150803), Section 1, Theorems 1.1 and 1.2.
- [A. Hayat, Boundary stabilization of 1D hyperbolic systems, *Annu. Rev. Control* 52 (2021), 222–242](https://doi.org/10.1016/j.arcontrol.2021.10.009), Section 3.2.
