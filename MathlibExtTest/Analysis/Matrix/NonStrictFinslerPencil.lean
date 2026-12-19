/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Matrix.NonStrictFinslerPencil
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for the non-strict Finsler lemma

A pencil can be nonnegative on the whole quadratic null cone without having a PSD member.
A different indefinite pencil has exactly one admissible multiplier, and its PSD member
is singular.
-/

namespace Matrix.NonStrictFinsler.Examples

private abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ
private def cross : Mat := !![0, 1; 1, 0]
private def axis : Mat := diagonal ![0, 1]
private def hyper : Mat := diagonal ![1, -1]
private lemma cross_symm : cross.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma cone_only (x : Fin 2 → ℝ) (hx : x ⬝ᵥ axis *ᵥ x = 0) : 0 ≤ x ⬝ᵥ cross *ᵥ x := by
  have h₁ : x 1 * x 1 = 0 := by simpa [axis, mulVec_diagonal, dotProduct, Fin.sum_univ_two] using hx
  have hz := mul_self_eq_zero.mp h₁
  simp [cross, dotProduct, mulVec, Fin.sum_univ_two, hz]

private lemma fails_coupling : ¬∀ x : Fin 2 → ℝ,
    axis *ᵥ x = 0 → x ⬝ᵥ cross *ᵥ x = 0 → cross *ᵥ x = 0 := by
  intro h
  let e : Fin 2 → ℝ := ![1, 0]
  have n0 : axis *ᵥ e = 0 := by ext i; fin_cases i <;> norm_num [e, axis, mulVec_diagonal]
  have m0 : e ⬝ᵥ cross *ᵥ e = 0 := by norm_num [e, cross, dotProduct, mulVec, Fin.sum_univ_two]
  have v := congrFun (h e n0 m0) 1
  norm_num [e, cross, mulVec, dotProduct, Fin.sum_univ_two] at v

private lemma no_multiplier : ¬∃ a : ℝ, (cross + a • axis).PosSemidef := by
  intro h
  have both := (exists_posSemidef_iff cross axis cross_symm (isSymm_diagonal _)).1.mp h
  exact fails_coupling both.2

example : (∀ x : Fin 2 → ℝ, x ⬝ᵥ axis *ᵥ x = 0 → 0 ≤ x ⬝ᵥ cross *ᵥ x) ∧
    (∀ a : ℝ, (cross + a • axis).det = -1) ∧ ¬∃ a : ℝ, (cross + a • axis).PosSemidef := by
  refine ⟨cone_only, fun a ↦ ?_, no_multiplier⟩
  rw [det_fin_two]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  norm_num [cross, axis, diagonal]

private lemma boundary (a : ℝ) : (-hyper + a • hyper).PosSemidef ↔ a = 1 := by
  constructor
  · intro h
    have h₀ := h.dotProduct_mulVec_nonneg (![1, 0] : Fin 2 → ℝ)
    have h₁ := h.dotProduct_mulVec_nonneg (![0, 1] : Fin 2 → ℝ)
    norm_num [hyper, dotProduct, mulVec, diagonal, Fin.sum_univ_two] at h₀ h₁
    linarith
  · rintro rfl; simp [PosSemidef.zero]

example : (∃! a : ℝ, (-hyper + a • hyper).PosSemidef) ∧
    (∀ x : Fin 2 → ℝ, x ⬝ᵥ hyper *ᵥ x = 0 → x ⬝ᵥ (-hyper) *ᵥ x = 0) ∧
    ¬∃ a : ℝ, (-hyper + a • hyper).PosDef := by
  refine ⟨⟨1, (boundary _).mpr rfl, fun a h ↦ (boundary a).mp h⟩, ?_, ?_⟩
  · intro x hx; simp [neg_mulVec, hx]
  · rintro ⟨a, ha⟩
    obtain rfl := (boundary a).mp ha.posSemidef
    have h := ha.dotProduct_mulVec_pos (x := (![1, 0] : Fin 2 → ℝ)) (by
      intro h; have e := congrFun h 0; norm_num at e)
    simp at h

example : (∃ a : ℝ, 0 < a ∧ (-(2 : ℝ) • axis + a • axis).PosSemidef) ∧
    (∃ a : ℝ, a < 0 ∧ (-(2 : ℝ) • axis + a • (-axis)).PosSemidef) := by
  let M := -(2 : ℝ) • axis
  have hN : axis.PosSemidef := PosSemidef.diagonal (by intro i; fin_cases i <;> norm_num)
  have hM : M.IsSymm := (isSymm_diagonal _).smul _
  have e : (M + (2 : ℝ) • axis).PosSemidef := by simp [M, neg_smul, PosSemidef.zero]
  have ee : (M + (-2 : ℝ) • (-axis)).PosSemidef := by simpa [smul_neg, neg_smul] using e
  have hp := exists_posSemidef_iff M axis hM (isSymm_diagonal _)
  have hn := exists_posSemidef_iff M (-axis) hM (isSymm_diagonal _).neg
  exact ⟨(hp.2 (hp.1.mp ⟨2, e⟩)).1 hN, (hn.2 (hn.1.mp ⟨-2, ee⟩)).2 (by simpa using hN)⟩

end Matrix.NonStrictFinsler.Examples
