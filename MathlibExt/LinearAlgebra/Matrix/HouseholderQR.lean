/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# Householder reflections and the first coordinate axis

In positive dimension over `ℝ`, a Householder matrix with a unit normal is symmetric and
orthogonal and represents reflection in the orthogonal complement of that normal. For a nonzero
vector, either signed Euclidean norm gives a target on the first coordinate axis, provided the
target differs from the input. The opposite-sign choice (with sign at zero taken as `1`) adds
magnitudes in the first coordinate of the difference. This is an exact-arithmetic statement, not
a floating-point error bound.

## References

* J. W. Demmel, Math 221 (Applied Numerical Linear Algebra), UC Berkeley, Fall 2024,
  Lecture 7 (4 October 2024), lines 199–216 of the typed notes:
  https://people.eecs.berkeley.edu/~demmel/ma221_Fall24/Lectures/Lecture_07.txt
-/

public section

open Matrix Submodule WithLp

namespace MathlibExt.LinearAlgebra.Matrix.QR

private theorem toEuclideanLin_reflector {n : ℕ} (u : Fin (n + 1) → ℝ)
    (hu : ‖toLp 2 u‖ = 1) :
    (1 - (2 : ℝ) • vecMulVec u u).toEuclideanLin =
      ((ℝ ∙ toLp 2 u)ᗮ.reflection).toLinearEquiv.toLinearMap := by
  apply LinearMap.ext
  intro v
  change _ = (ℝ ∙ toLp 2 u)ᗮ.reflection v
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply, neg_sub, hu]
  simp only [Matrix.toLpLin_apply, sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec,
    op_smul_eq_smul, toLp_sub, toLp_smul, toLp_ofLp, RCLike.ofReal_one, one_pow, div_one,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  simp only [two_smul]

/-- **A Householder reflection maps a vector to a multiple of the first unit vector.**
In real dimension `n + 1`, let `e₁` be the unit vector at coordinate `0`. For every Euclidean unit
vector `u`, the matrix `H = I - 2 u uᵀ` is symmetric, satisfies `H Hᵀ = I`, and represents
reflection in the hyperplane perpendicular to `u`. For each nonzero `x` and either signed Euclidean
norm `c = ±‖x‖₂` with `x ≠ c e₁`, the difference `y = x - c e₁` normalizes to a unit vector and
its Householder matrix sends `x` to `c e₁`. For `c = -s ‖x‖₂`, where `s = -1` if `x₁ < 0` and
`s = 1` otherwise (including at `0`), the target differs from `x`, and `y` has first coordinate
`x₁ + s ‖x‖₂` and all other coordinates unchanged. In particular `|y₁| = |x₁| + ‖x‖₂`, the
exact identity behind the choice to avoid cancellation in forming `y₁`.

Source: J. W. Demmel, Math 221, Lecture 7 (4 October 2024), lines 199–216. -/
theorem householder_reflection_maps_to_first (n : ℕ) :
    let e₁ : Fin (n + 1) → ℝ := Pi.single 0 1
    (∀ u : Fin (n + 1) → ℝ, ‖toLp 2 u‖ = 1 →
      let H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := 1 - (2 : ℝ) • vecMulVec u u
      Hᵀ = H ∧ H * Hᵀ = 1 ∧
        H.toEuclideanLin = ((ℝ ∙ toLp 2 u)ᗮ.reflection).toLinearEquiv.toLinearMap) ∧
    (∀ x : Fin (n + 1) → ℝ, x ≠ 0 →
      (∀ c : ℝ, (c = ‖toLp 2 x‖ ∨ c = -‖toLp 2 x‖) → x ≠ c • e₁ →
        let y := x - c • e₁
        let u := ‖toLp 2 y‖⁻¹ • y
        ‖toLp 2 u‖ = 1 ∧ (1 - (2 : ℝ) • vecMulVec u u) *ᵥ x = c • e₁) ∧
      (let s : ℝ := if x 0 < 0 then -1 else 1
       let c := -s * ‖toLp 2 x‖
       let y := x - c • e₁
       (c = ‖toLp 2 x‖ ∨ c = -‖toLp 2 x‖) ∧ x ≠ c • e₁ ∧
         y 0 = x 0 + s * ‖toLp 2 x‖ ∧ (∀ i ≠ 0, y i = x i) ∧
         |y 0| = |x 0| + ‖toLp 2 x‖)) := by
  intro e₁
  refine ⟨?_, ?_⟩
  · intro u hu H
    have ht : Hᵀ = H := by simp [H, transpose_vecMulVec]
    have hreflect : H.toEuclideanLin =
        ((ℝ ∙ toLp 2 u)ᗮ.reflection).toLinearEquiv.toLinearMap := toEuclideanLin_reflector u hu
    refine ⟨ht, ?_, hreflect⟩
    rw [ht]
    apply (Matrix.toEuclideanLin (𝕜 := ℝ)).injective
    rw [Matrix.toLpLin_mul_same, Matrix.toLpLin_one, hreflect]
    apply LinearMap.ext
    intro v
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toLinearEquiv, LinearMap.id_apply] using
      Submodule.reflection_reflection (ℝ ∙ toLp 2 u)ᗮ v
  · intro x hx
    refine ⟨?_, ?_⟩
    · intro c hc hxc y u
      have hy : toLp 2 y ≠ 0 := fun h => hxc (sub_eq_zero.mp ((WithLp.toLp_eq_zero 2).mp h))
      have hy' : ‖toLp 2 y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
      have hu : ‖toLp 2 u‖ = 1 := by
        rw [show toLp 2 u = ‖toLp 2 y‖⁻¹ • toLp 2 y from toLp_smul _ _ _, norm_smul,
          norm_inv, norm_norm, inv_mul_cancel₀ hy']
      refine ⟨hu, ?_⟩
      have he : ‖toLp 2 e₁‖ = 1 := by
        simp [e₁, PiLp.toLp_single, PiLp.norm_single]
      have hnorm : ‖toLp 2 x‖ = ‖toLp 2 (c • e₁)‖ := by
        rw [toLp_smul, norm_smul, he, mul_one]
        rcases hc with rfl | rfl <;> simp
      have hspan : (ℝ ∙ toLp 2 u) = ℝ ∙ (toLp 2 x - toLp 2 (c • e₁)) := by
        change (ℝ ∙ toLp 2 (‖toLp 2 y‖⁻¹ • y)) = ℝ ∙ (toLp 2 x - toLp 2 (c • e₁))
        rw [toLp_smul, Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (inv_ne_zero hy'))]
        exact congrArg (fun z : EuclideanSpace ℝ (Fin (n + 1)) => ℝ ∙ z) (toLp_sub 2 _ _)
      apply WithLp.toLp_injective 2
      rw [← show (1 - (2 : ℝ) • vecMulVec u u).toEuclideanLin (toLp 2 x) =
        toLp 2 ((1 - (2 : ℝ) • vecMulVec u u) *ᵥ x) from rfl, toEuclideanLin_reflector u hu]
      change (ℝ ∙ toLp 2 u)ᗮ.reflection (toLp 2 x) = _
      exact (congrArg (fun K : Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1))) =>
        Kᗮ.reflection (toLp 2 x)) hspan).trans (Submodule.reflection_sub hnorm)
    · intro s c y
      have hy₀ : y 0 = x 0 + s * ‖toLp 2 x‖ := by
        simp [y, c, e₁, sub_eq_add_neg]
      have hpos : 0 < ‖toLp 2 x‖ := norm_pos_iff.mpr (by simpa using hx)
      have habs : |y 0| = |x 0| + ‖toLp 2 x‖ := by
        rw [hy₀]
        by_cases h : x 0 < 0
        · simpa only [s, ite_eq_left h, neg_one_mul, ← sub_eq_add_neg, abs_of_neg h,
            abs_of_neg (sub_neg_of_lt (h.trans hpos)), neg_sub] using
              sub_eq_neg_add ‖toLp 2 x‖ (x 0)
        · have hx₀ := le_of_not_gt h
          simp [s, h, abs_of_nonneg hx₀, abs_of_nonneg (add_nonneg hx₀ hpos.le)]
      refine ⟨?_, ?_, hy₀, ?_, habs⟩
      · by_cases h : x 0 < 0 <;> simp [c, s, h]
      · intro heq
        have hzero : y 0 = 0 := by simp [y, heq]
        rw [hzero, abs_zero] at habs
        exact (add_pos_of_nonneg_of_pos (abs_nonneg _) hpos).ne' habs.symm
      · intro i hi
        simp [y, e₁, Pi.single_eq_of_ne hi]

end MathlibExt.LinearAlgebra.Matrix.QR
