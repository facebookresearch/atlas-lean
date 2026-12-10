# Is Classical Solution

Classical solution of the chemotaxis May-Nowak system (P) with homogeneous
Neumann boundary conditions and initial data `u0, v0, w0`: continuous on
`closure Ω × [0,∞)`; `C^2` in space on `Ω` and on `closure Ω` for each `t > 0`;
`C^1` in time on `(0,∞)` for each `x ∈ closure Ω`; jointly `C^{2,1}` up to the
spatial boundary for `t > 0` (first and second spatial within-derivatives and
time derivatives are jointly continuous on `closure Ω × (0,∞)`); `v` satisfies
the source's time continuity into `W^{1,q}(Ω)` for `q > n` via the stand-in
that its spatial within-gradients are Cauchy in `L^q(Ω)` as `t → 0+`
(for bounded `Ω`, `L^q` continuity at positive times follows from joint continuity);
satisfying the three equations pointwise on `Ω × (0,∞)`; zero normal derivative
on `∂Ω × (0,∞)` via `fderivWithin` on `closure Ω` paired with the inward
signed-distance gradient; and the initial conditions on `closure Ω`.
The chemotaxis term `∇·(u∇v)` is written in product-rule form
`⟨∇u,∇v⟩ + u Δv`, which agrees with the divergence form for `C^2` functions.

## Sources

- M. Fuest, Boundedness enforced by mildly saturated conversion in a chemotaxis-May-Nowak model for virus infection, arXiv:1809.10960, system (P) in Section 1 and the solution class of Theorem 1.1, stated there for a smooth bounded domain.
