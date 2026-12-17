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
- [One-dimensional quasilinear hyperbolic balance law on a bounded interval](one-dimensional-quasilinear-hyperbolic-balance-law.md)
- [Hayat’s interior inequality for positive characteristic weights](hayat-interior-weight-inequality.md)
- [Hayat’s endpoint condition for weighted boundary feedback](hayat-endpoint-weight-condition.md)

## Proof depends on


- [Bastin–Coron spatially weighted Lyapunov stability for nonuniform 2×2 balance laws](bastin-coron-nonuniform-2x2-balance-law-lyapunov.md)
- [Coron–Bastin C¹ exponential stabilization and sharp gap between ρ∞ and ρ₁](c1-dissipative-condition-vs-l2-condition.md)
- [Uniform weighted decay for smooth hyperbolic trajectories](hayat-uniform-even-exponent-decay.md)
- [Passage from uniform weighted norm decay to C¹ decay](hayat-weighted-norm-limit-c1.md)

## Expansion

1. The interior page states the row-dominance inequality in arXiv:1801.02353v2, equation (3.1), with the sign conversion for a source on the right-hand side. The endpoint page states the squared contraction used in (4.49)–(4.51), rather than the unsquared left-hand side printed in (3.2). Verify the precise correspondence with the published Section 1, Condition (C) and Theorem 1.1.
2. The even-exponent page states the uniform decay derived from the interior and boundary flux estimates for the combined state and diagonalized time-derivative functional along small $C^2$ trajectories. Justify the extension of both estimates to $C^1$ trajectories, including compatibility of the approximating data, the boundary traces, and preservation of the exponent-independent smallness threshold.
3. The norm-limit page takes the limit of the sum of the two rooted integrals defined in (4.19) and (4.53), rather than the squared expression printed in (4.62). It compares the limit with the $C^1$ norm without assuming $H^2$ regularity. Applying this conditional result to $C^1$ trajectories requires the extension in item 2.
4. Identify and state the specialized explicit feedback criteria for $2\times2$ inhomogeneous systems attributed to the published Theorem 1.2, including their hypotheses and any exceptional cases. Neither the general endpoint condition nor the existing quadratic Lyapunov result for $2\times2$ systems establishes those specialized $C^1$ criteria.

## Sources


- [A. Hayat, Boundary stability of 1-D nonlinear inhomogeneous hyperbolic systems for the $C^1$ norm, *SIAM J. Control Optim.* 57 (2019), 3603–3638](https://doi.org/10.1137/17M1150803), Section 1, Theorems 1.1 and 1.2.
- [A. Hayat, Boundary stabilization of 1D hyperbolic systems, *Annu. Rev. Control* 52 (2021), 222–242](https://doi.org/10.1016/j.arcontrol.2021.10.009), Section 3.2.
- A. Hayat, "Exponential stability of general 1-D quasilinear systems with source terms for the C¹ norm under boundary conditions", arXiv:1801.02353v2 (2018), preprint of the SIAM Journal on Control and Optimization article (2019), doi:10.1137/17M1150803; Proposition 2.1, Theorem 3.1, Section 4, and Appendix A.1.

