/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The real part of ⟪ψ, Q P ψ⟫ for two orthogonal projections

For orthogonal projections `P`, `Q` (idempotent and self-adjoint linear maps) on a complex inner
product space and a unit vector `ψ`, `Re ⟪ψ, Q (P ψ)⟫ ≥ -1 / 8`, and the bound is attained in
`ℂ²`. Writing `⟪ψ, Q P ψ⟫ = ⟪Q ψ, P ψ⟫` and expanding `‖P ψ + Q ψ - ψ / 2‖² ≥ 0`-type estimates
gives the bound; it is attained by two rank-one projections whose chosen generators have inner
product `−1/2` (the principal angle between their unoriented lines is `π / 3`).

## Main results

* `InnerProductSpace.neg_one_div_eight_le_re_inner_comp_projection`
-/

@[expose] public section

open scoped InnerProductSpace

namespace InnerProductSpace

/-- For orthogonal projections `P`, `Q` and `‖ψ‖ = 1`, `-1 / 8 ≤ Re ⟪ψ, Q (P ψ)⟫`, with equality
for suitable projections and a unit vector in `EuclideanSpace ℂ (Fin 2)`. -/
theorem neg_one_div_eight_le_re_inner_comp_projection
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (P Q : H →ₗ[ℂ] H) (ψ : H)
    (hP_idem : P.comp P = P) (hQ_idem : Q.comp Q = Q)
    (hP_symm : ∀ x y : H, ⟪P x, y⟫_ℂ = ⟪x, P y⟫_ℂ)
    (hQ_symm : ∀ x y : H, ⟪Q x, y⟫_ℂ = ⟪x, Q y⟫_ℂ)
    (hψ : ‖ψ‖ = 1) :
    -(1 : ℝ) / 8 ≤ (⟪ψ, Q (P ψ)⟫_ℂ).re ∧
      ∃ (P₀ Q₀ : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2))
        (ψ₀ : EuclideanSpace ℂ (Fin 2)),
        P₀.comp P₀ = P₀ ∧ Q₀.comp Q₀ = Q₀ ∧
        (∀ x y, ⟪P₀ x, y⟫_ℂ = ⟪x, P₀ y⟫_ℂ) ∧
        (∀ x y, ⟪Q₀ x, y⟫_ℂ = ⟪x, Q₀ y⟫_ℂ) ∧
          ‖ψ₀‖ = 1 ∧ (⟪ψ₀, Q₀ (P₀ ψ₀)⟫_ℂ).re = -(1 : ℝ) / 8 := by
  constructor
  · let x := P ψ
    let y := Q ψ
    have hPx : P x = x := by
      change P (P ψ) = P ψ
      exact LinearMap.congr_fun hP_idem ψ
    have hQy : Q y = y := by
      change Q (Q ψ) = Q ψ
      exact LinearMap.congr_fun hQ_idem ψ
    have hnormx_sq : ‖x‖ ^ 2 = (⟪ψ, x⟫_ℂ).re := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ) x]
      calc
        (⟪x, x⟫_ℂ).re = (⟪P ψ, x⟫_ℂ).re := by rw [show P ψ = x from rfl]
        _ = (⟪ψ, P x⟫_ℂ).re := congrArg Complex.re (hP_symm ψ x)
        _ = (⟪ψ, x⟫_ℂ).re := by rw [hPx]
    have hnormy_sq : ‖y‖ ^ 2 = (⟪ψ, y⟫_ℂ).re := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ) y]
      calc
        (⟪y, y⟫_ℂ).re = (⟪Q ψ, y⟫_ℂ).re := by rw [show Q ψ = y from rfl]
        _ = (⟪ψ, Q y⟫_ℂ).re := congrArg Complex.re (hQ_symm ψ y)
        _ = (⟪ψ, y⟫_ℂ).re := by rw [hQy]
    have htarget : (⟪ψ, Q x⟫_ℂ).re = (⟪y, x⟫_ℂ).re := by
      rw [← hQ_symm ψ x, show Q ψ = y from rfl]
    rw [show P ψ = x from rfl, htarget]
    have hmain :
        (⟪y, x⟫_ℂ).re =
          ‖x + y - (1 / 2 : ℝ) • ψ‖ ^ 2 / 2 - (1 : ℝ) / 8 := by
      rw [norm_sub_sq (𝕜 := ℂ), norm_add_sq (𝕜 := ℂ), hnormx_sq, hnormy_sq]
      rw [← Complex.coe_smul]
      simp only [norm_smul, hψ, mul_one, inner_smul_left, inner_add_right, starRingEnd_apply,
      inner_re_symm]
      norm_num [Complex.mul_re]
      ring_nf
      exact inner_re_symm (𝕜 := ℂ) y x
    rw [hmain]
    have hsquare : 0 ≤ ‖x + y - (1 / 2 : ℝ) • ψ‖ ^ 2 := sq_nonneg _
    linarith
  · let ψ₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![(1 : ℂ), (0 : ℂ)]
    let a₁ : EuclideanSpace ℂ (Fin 2) :=
      WithLp.toLp 2 ![(1 / 2 : ℂ), (Real.sqrt 3 / 2 : ℂ)]
    let a₂ : EuclideanSpace ℂ (Fin 2) :=
      WithLp.toLp 2 ![(1 / 2 : ℂ), (-Real.sqrt 3 / 2 : ℂ)]
    let proj : EuclideanSpace ℂ (Fin 2) →
        EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) := fun v =>
      (InnerProductSpace.rankOne ℂ v v).toLinearMap
    have hproj (v z : EuclideanSpace ℂ (Fin 2)) : proj v z = ⟪v, z⟫_ℂ • v := by
      rfl
    have hsqrt : (Real.sqrt 3) ^ 2 = 3 := by norm_num
    have hsqrt_nonneg : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg _
    have hψ₀ : ‖ψ₀‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      simp [ψ₀]
    have ha₁ : ‖a₁‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      simp [a₁, abs_of_nonneg hsqrt_nonneg]
      nlinarith
    have ha₂ : ‖a₂‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      simp [a₂, abs_of_nonneg hsqrt_nonneg]
      nlinarith
    have hidem (v : EuclideanSpace ℂ (Fin 2)) (hv : ‖v‖ = 1) :
        (proj v).comp (proj v) = proj v := by
      ext z
      simp only [LinearMap.comp_apply, hproj]
      rw [inner_smul_right, inner_self_eq_norm_sq_to_K, hv]
      norm_num
    have hsymm (v x y : EuclideanSpace ℂ (Fin 2)) :
        ⟪proj v x, y⟫_ℂ = ⟪x, proj v y⟫_ℂ := by
      rw [hproj, hproj, inner_smul_left, inner_smul_right, inner_conj_symm]
      ring
    have h₁ : ⟪a₁, ψ₀⟫_ℂ = 1 / 2 := by
      simp [a₁, ψ₀, PiLp.inner_apply]
      norm_num [Complex.ext_iff]
    have h₂ : ⟪a₂, a₁⟫_ℂ = -(1 : ℂ) / 2 := by
      simp only [one_div, PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_two, Fin.isValue,
        Matrix.cons_val_zero, map_inv₀, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        map_div₀, map_neg, Complex.conj_ofReal, a₂, a₁]
      norm_num [Complex.ext_iff]
      constructor
      · have hre : ((-((Real.sqrt 3 : ℂ)) / (starRingEnd ℂ) 2)).re =
            - Real.sqrt 3 / 2 := by
          norm_num [Complex.ext_iff, Complex.div_re]
          ring
        rw [hre]
        nlinarith
      · norm_num [Complex.ext_iff, Complex.div_im]
    have h₃ : ⟪ψ₀, a₂⟫_ℂ = 1 / 2 := by
      simp [a₂, ψ₀, PiLp.inner_apply]
    refine ⟨proj a₁, proj a₂, ψ₀, hidem a₁ ha₁, hidem a₂ ha₂,
      fun x y => hsymm a₁ x y, fun x y => hsymm a₂ x y, hψ₀, ?_⟩
    rw [hproj, hproj, inner_smul_right, inner_smul_right, h₁, h₂, h₃]
    norm_num

end InnerProductSpace
