/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.CarlitzLevineReciprocal
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# A non-Cauchy denominator matrix and a full-rank control

The rank-two matrix below is not itself a sum of a row and a column parameter. Replacing
its bottom-right entry by eight preserves the nonzero-entry condition but destroys the
reciprocal determinant identity.
-/

namespace Matrix.CarlitzLevine.Examples
private abbrev F := Fin 3
private def base (x : ℂ) : Matrix F F ℂ := !![1, 1, 1; 1, 2, 3; 3, 5, x]
private noncomputable def B (x : ℂ) : Matrix F F ℂ := fun i j ↦ (base x i j)⁻¹
private noncomputable def sqB (x : ℂ) : Matrix F F ℂ := fun i j ↦ (B x i j) ^ 2
private lemma rank_two : (base 7).rank ≤ 2 := by
  let U : Matrix F (Fin 2) ℂ := !![1, 0; 0, 1; 1, 2]
  let V : Matrix (Fin 2) F ℂ := !![1, 1, 1; 1, 2, 3]
  have e : base 7 = U * V := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [base, U, V, Matrix.mul_apply, Fin.sum_univ_two]
  exact e ▸ (rank_mul_le_left U V).trans U.rank_le_width
private lemma nz (x : ℂ) (hx : x ≠ 0) (i j : F) : base x i j ≠ 0 := by
  fin_cases i <;> fin_cases j <;> norm_num [base, hx]
example : ¬∃ a b : F → ℂ, ∀ i j, base 7 i j = a i + b j := by
  rintro ⟨a, b, h⟩
  have e : base 7 0 0 + base 7 1 1 = base 7 1 0 + base 7 0 1 := by simp only [h]; ring
  norm_num [base] at e

private lemma rank_two_id : (sqB 7).det = (B 7).det * (B 7).permanent :=
  det_reciprocal_sq (base 7) rank_two (nz 7 (by norm_num))
example : (B 7).permanent = 239 / 315 := by
  have h := rank_two_id
  norm_num [Matrix.det_fin_three, B, sqB, base] at h ⊢
  linear_combination h * (-315 / 2)

private def qb : Matrix F F ℚ := !![1, 1, 1; 1, 1 / 2, 1 / 3; 1 / 3, 1 / 5, 1 / 8]
private lemma full_per : (B 8).permanent = 527 / 720 := by
  have e : B 8 = qb.map (Rat.castHom ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [B, base, qb]
  have h : qb.permanent = 527 / 720 := by decide +kernel
  rw [e, permanent]
  change ∑ σ : Equiv.Perm F, ∏ i : F, Rat.castHom ℂ (qb (σ i) i) = _
  simp only [← map_prod, ← map_sum]; change Rat.castHom ℂ qb.permanent = _
  rw [h]; norm_num
private lemma full_rank : (base 8).rank = 3 := by
  exact Matrix.rank_of_det_ne_zero (by norm_num [Matrix.det_fin_three, base])
private lemma full_fails : (sqB 8).det ≠ (B 8).det * (B 8).permanent := by
  rw [full_per]; norm_num [Matrix.det_fin_three, sqB, B, base]

-- A rank-one example has two proportional, nonidentical rows; the permanent need not vanish.
example : let A : Matrix (Fin 2) (Fin 2) ℂ := !![1, 2; 2, 4]
    let R : Matrix (Fin 2) (Fin 2) ℂ := fun i j ↦ (A i j)⁻¹
    R.det = 0 ∧ R 0 0 * R 1 1 + R 0 1 * R 1 0 = 1 / 2 := by
  intro A R
  rw [det_fin_two]; norm_num [A, R]

end Matrix.CarlitzLevine.Examples
