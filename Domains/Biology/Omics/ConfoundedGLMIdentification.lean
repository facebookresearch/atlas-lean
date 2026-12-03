/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.ColumnSpaceProjection

/-!
# Identification of the direct effects in a confounded GLM

For `p` genes with natural parameters `θ = B x + Γ z` (direct effects `B ∈ ℝ^(p×d)` of observed
covariates `x`, loadings `Γ ∈ ℝ^(p×r)` of unmeasured confounders `z`), the projection
`P_Γ^⊥ = I - P_Γ` onto the orthogonal complement of the column space of `Γ` removes the
confounders, but it also removes the part `P_Γ B` of the direct effects. Proposition 1 of Du,
Wasserman and Roeder shows that this part is negligible as `p → ∞` when the spiked matrix
`Γ Σ_w Γᵀ` has a large `r`-th eigenvalue `τ_p`, balanced diagonal entries, and the columns of `B`
have `ℓ¹` norms `o(τ_p)`: then `B = P_Γ^⊥ B + o(1)`.

## Main results

* `directEffect_identification`: Proposition 1, the entrywise limit `B_p - P_Γp^⊥ B_p → 0` and the
  Frobenius bound `‖P_Γp B_p‖_F ≤ M √p ‖B_p‖_(1,1) / τ_p`.

The finite-`p` inequalities behind it are in
`MathlibExt.LinearAlgebra.Matrix.ColumnSpaceProjection`.

## References

* J.-H. Du, L. Wasserman and K. Roeder, "Simultaneous inference for generalized linear models
  with unmeasured confounders", arXiv:2309.07261v5, Section 2.1 and Appendix A.
-/

@[expose] public section

namespace Domains.Biology.Omics.ConfoundedGLM

open Matrix Filter Asymptotics Finset Topology
open MathlibExt.Probability.Statistics.LinearModel

section Identification

variable {d r : ℕ}

/-- **Identification of the direct effects.** Fix the number `d` of covariates and the number `r` of
confounders, and let the number `p` of genes grow. For each `p` let `Γ_p ∈ ℝ^(p×r)` be the loadings,
`Σ_(w,p)` a symmetric `r × r` matrix (the covariance of the uncorrelated latent component),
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

Source: J.-H. Du, L. Wasserman and K. Roeder, "Simultaneous inference for generalized linear
models with unmeasured confounders", arXiv:2309.07261v5,
Section 2.1, Proposition 1 and its proof in Appendix A, (A.1). -/
theorem directEffect_identification (Γ : ∀ p : ℕ, Matrix (Fin p) (Fin r) ℝ)
    (Sw : ℕ → Matrix (Fin r) (Fin r) ℝ) (B : ∀ p : ℕ, Matrix (Fin p) (Fin d) ℝ)
    (τ : ℕ → ℝ) (hSw : ∀ p, (Sw p).IsHermitian) (hτ : ∃ c > 0, ∀ p, c ≤ τ p)
    (hspike : ∀ᶠ p in atTop, τ p ≤ sortedEigenvalue (Γ p * Sw p * (Γ p)ᵀ) r) {M : ℝ}
    (hM : ∀ᶠ p in atTop, ∀ j, (Γ p * Sw p * (Γ p)ᵀ) j j ≤ M)
    (hB : ∀ ℓ, (fun p => ∑ j, |B p j ℓ|) =o[atTop] τ) :
    (∀ ε > 0, ∀ᶠ p in atTop, ∀ j ℓ,
      |B p j ℓ - (residualMatrix (Γ p) * B p) j ℓ| ≤ ε) ∧
      ∀ᶠ p in atTop, √(∑ j, ∑ ℓ, (hatMatrix (Γ p) * B p) j ℓ ^ 2) ≤
        M * √(p : ℝ) * (∑ j, ∑ ℓ, |B p j ℓ|) / τ p := by
  obtain ⟨c, hc, hcτ⟩ := hτ
  have hτpos : ∀ p, 0 < τ p := fun p => hc.trans_le (hcτ p)
  have hsp : ∀ᶠ p in atTop,
      τ p ≤ sortedEigenvalue (Γ p * Sw p * (Γ p)ᵀ) (Fintype.card (Fin r)) := by
    simpa using hspike
  refine ⟨fun ε hε => ?_, ?_⟩
  · have hlim : ∀ ℓ, Tendsto (fun p => |M| * ((∑ j, |B p j ℓ|) / τ p)) atTop (𝓝 0) := fun ℓ => by
      simpa using ((hB ℓ).tendsto_div_nhds_zero).const_mul |M|
    have hev : ∀ᶠ p in atTop, ∀ ℓ, |M| * ((∑ j, |B p j ℓ|) / τ p) ≤ ε :=
      eventually_all.2 fun ℓ => (hlim ℓ).eventually (ge_mem_nhds hε)
    filter_upwards [hM, hev, hsp] with p hMp hevp hspp j ℓ
    have hPB : B p - residualMatrix (Γ p) * B p = hatMatrix (Γ p) * B p := by
      rw [residualMatrix, Matrix.sub_mul, Matrix.one_mul, sub_sub_cancel, hatMatrix]
    rw [← Matrix.sub_apply, hPB]
    calc |(hatMatrix (Γ p) * B p) j ℓ| ≤ M / τ p * ∑ l, |B p l ℓ| :=
          abs_hatMatrix_mul_apply_le (hSw p) (hτpos p) hspp hMp (B p) j ℓ
      _ ≤ |M| * ((∑ l, |B p l ℓ|) / τ p) := by
          rw [div_mul_eq_mul_div, mul_div_assoc]
          exact mul_le_mul_of_nonneg_right (le_abs_self M)
            (div_nonneg (sum_nonneg fun l _ => abs_nonneg _) (hτpos p).le)
      _ ≤ ε := hevp ℓ
  · filter_upwards [hM, hsp] with p hMp hspp
    have h := sqrt_sum_sq_hatMatrix_mul_le_sqrt_card (hSw p) (hτpos p) hspp hMp (B p)
    rw [Fintype.card_fin] at h
    calc √(∑ j, ∑ ℓ, (hatMatrix (Γ p) * B p) j ℓ ^ 2) ≤
          √(p : ℝ) * (M / τ p) * ∑ j, ∑ ℓ, |B p j ℓ| := h
      _ = M * √(p : ℝ) * (∑ j, ∑ ℓ, |B p j ℓ|) / τ p := by ring


end Identification

end Domains.Biology.Omics.ConfoundedGLM
