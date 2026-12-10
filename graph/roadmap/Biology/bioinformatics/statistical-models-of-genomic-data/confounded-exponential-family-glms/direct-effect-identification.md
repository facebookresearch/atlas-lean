# Identification of the direct effects

Fix the number `d` of covariates and the number `r` of
confounders, and let the number `p` of genes grow. For each `p` let `Γ_p ∈ ℝ^(p×r)` be the loadings,
`Σ_(w,p)` a symmetric `r × r` matrix (the covariance of the latent component `w`),
`B_p ∈ ℝ^(p×d)` the direct effects and `S_p = Γ_p Σ_(w,p) Γ_pᵀ`. Suppose that a sequence `τ_p`,
bounded below by a constant `c > 0`, satisfies as `p → ∞`:

* `λ_r(S_p) ≥ τ_p` eventually, where `λ_r` is the `r`-th largest eigenvalue
  (`Matrix.sortedEigenvalue`);
* `(S_p)_jj ≤ M` for every gene `j`, eventually (the source's `max_j (S_p)_jj = O(1)`, with the
  constant named);
* `‖B_(p,ℓ)‖₁ = o(τ_p)` for each column `ℓ` of `B_p` (the source's `max_ℓ ‖B_ℓ‖₁ = o(τ_p)`, for the
  fixed `d`).

Then `B_p = P_Γp^⊥ B_p + o(1)` entrywise: for every `ε > 0`, eventually every entry of
`B_p - P_Γp^⊥ B_p = P_Γp B_p` has absolute value at most `ε`. Moreover, eventually
`‖P_Γp B_p‖_F ≤ M √p ‖B_p‖_(1,1) / τ_p`, the bound `‖P_Γ B‖_F ≲ √p ‖B‖_(1,1) / τ_p` of the source
with its constant. Here `P_Γ = Γ (Γᵀ Γ)⁻¹ Γᵀ` is the hat matrix (`hatMatrix`), `P_Γ^⊥ = I - P_Γ`
the residual-maker matrix (`residualMatrix`) and
`‖B‖_(1,1) = ∑_(j,ℓ) |B_jℓ|`. Only an upper bound on the diagonal of `S_p` and the symmetry of
`Σ_(w,p)` are used. That `P_Γ` and `B` are determined, asymptotically, by the second moments of
`(x, θ)` is `directEffect_asymptotically_identified`.

## Sources

- J.-H. Du, L. Wasserman and K. Roeder, "Simultaneous inference for generalized linear models with unmeasured confounders", arXiv:2309.07261v5, Section 2.1, Proposition 1 and its proof in Appendix A, (A.1).
