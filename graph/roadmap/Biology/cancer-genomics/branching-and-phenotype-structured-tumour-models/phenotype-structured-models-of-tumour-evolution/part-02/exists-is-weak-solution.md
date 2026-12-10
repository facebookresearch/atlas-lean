# Global weak solutions of the multiphase glioma–acidity model

Let the model parameters `p`
satisfy `K_cm ≤ K_cn ≤ K_mn` with `K_cn = K_cm`, and the positivity conditions (4.3)–(4.4)
(`Params.PositivityConditions`). Let `Ω ⊆ ℝⁿ` be open, connected and bounded, with Lipschitz
boundary: for every boundary point `x` of `Ω` there are `r > 0`, a unit vector `e` and a Lipschitz
function `γ : ℝⁿ → ℝ` with `Ω ∩ B(x, r) = {y ∈ B(x, r) : ⟪y, e⟫ < γ(y - ⟪y, e⟫ e)}`. Let the
reaction terms `f_c, f_m, f_h` be Lipschitz on the closed state set with the sign conditions of
`ReactionHypotheses`, let the total flux `J_sum` lie in `L²((0, T) × Ω)` for every `T > 0` and be
divergence-free with zero normal component in the weak sense (`TotalFluxAdmissible`), and let
`(u_c0, u_m0, h_0)` satisfy `u_c0, u_m0 ∈ L^∞(Ω)`, `h_0 ∈ L²(Ω)` with values in the closed state
set almost everywhere (`IsInitialDatum`). Then there are `u_c, u_m, h` and spatial gradient
witnesses `Du_c, Du_m, Dh` forming a global weak solution of the no-flux problem with these data,
with values in the closed state set (`IsWeakSolution`).

## Sources

- P. Kumar, C. Surulescu, A. Zhigun, *Multiphase modelling of glioma pseudopalisading under acidosis*, arXiv:2106.15241 (2021), Theorem 4.3 with conditions (4.3)–(4.4) and (4.12a)–(4.12c) and solution notion (4.13)–(4.14), in the case $K_{cn} = K_{cm}$, for the system (3.51a)–(3.51c), (3.11); the theorem takes any total flux in $L^2_{\mathrm{loc}}([0, \infty); L^2(\Omega)^n)$ and does not assume (3.51d).
