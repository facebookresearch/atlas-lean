/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.AccretiveDeterminantComparison
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Exact tests for the accretive determinant inequalities

The tests compute the determinants directly, without invoking either inequality. The first
pair attains the lower bound despite not commuting; the second lies strictly between the
bounds. The common-kernel pair has both determinants zero, and the identity pair rules out
an upper factor of one.
-/

namespace AccretiveDet.Examples

open Matrix Complex
open scoped ComplexOrder

/- Projection onto the first coordinate, the outer square of `(1, 0)`. -/
private def firstProj : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]

/- The all-ones matrix, the outer square of `(1, 1)`. -/
private def onesGram : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 1, 1]

/- The diagonal matrix with diagonal `(1, 2)`. -/
private def diagOneTwo : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 2]

private lemma firstProj_posSemidef : firstProj.PosSemidef := by
  let v : Fin 2 → ℂ := ![1, 0]
  have h : firstProj = vecMulVec v (star v) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [firstProj, vecMulVec, v]
  rw [h]
  exact posSemidef_vecMulVec_self_star _

private lemma onesGram_posSemidef : onesGram.PosSemidef := by
  let v : Fin 2 → ℂ := fun _ ↦ 1
  have h : onesGram = vecMulVec v (star v) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [onesGram, vecMulVec, v]
  rw [h]
  exact posSemidef_vecMulVec_self_star _

private lemma diagOneTwo_posSemidef : diagOneTwo.PosSemidef := by
  have h : diagOneTwo = diagonal ![(1 : ℂ), 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diagOneTwo, diagonal]
  rw [h, posSemidef_diagonal_iff]
  intro i
  fin_cases i <;> norm_num

private lemma firstProj_onesGram_not_commute : ¬ Commute firstProj onesGram := by
  intro h
  have hh := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) h.eq
  norm_num [firstProj, onesGram, mul_apply, Fin.sum_univ_two] at hh

private lemma diagOneTwo_onesGram_not_commute : ¬ Commute diagOneTwo onesGram := by
  intro h
  have hh := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) h.eq
  norm_num [diagOneTwo, onesGram, mul_apply, Fin.sum_univ_two] at hh

private lemma singular_pair_dets : firstProj.det = 0 ∧ onesGram.det = 0 := by
  norm_num [firstProj, onesGram, det_fin_two]

private lemma singular_sum_det : (firstProj + onesGram).det = 1 := by
  norm_num [firstProj, onesGram, det_fin_two, add_apply]

private lemma singular_accretive_det : (firstProj + I • onesGram).det = I := by
  simp [firstProj, onesGram, det_fin_two, smul_eq_mul]
  linear_combination I_mul_I

/- Equality in the lower bound for the singular, noncommuting pair. -/
private lemma singular_lower_eq :
    ‖(firstProj + I • onesGram).det‖ = ‖(firstProj + onesGram).det‖ := by
  simp [singular_sum_det, singular_accretive_det]

private lemma strict_sum_det : (diagOneTwo + onesGram).det = 5 := by
  norm_num [diagOneTwo, onesGram, det_fin_two, add_apply]

private lemma strict_accretive_det : (diagOneTwo + I • onesGram).det = 2 + 3 * I := by
  simp [diagOneTwo, onesGram, det_fin_two, smul_eq_mul]
  linear_combination I_mul_I

private lemma strict_accretive_norm : ‖(diagOneTwo + I • onesGram).det‖ = Real.sqrt 13 := by
  rw [strict_accretive_det, Complex.norm_def, Complex.normSq_apply]
  norm_num [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]

/- The quotient of determinant norms is exactly `5 / √13`. -/
private lemma strict_ratio : ‖(diagOneTwo + onesGram).det‖ / ‖(diagOneTwo + I • onesGram).det‖ =
    5 / Real.sqrt 13 := by
  rw [strict_sum_det, strict_accretive_norm]
  norm_num

/- Neither bound is attained by the second noncommuting pair. -/
private lemma strict_two_sided :
    1 < ‖(diagOneTwo + onesGram).det‖ / ‖(diagOneTwo + I • onesGram).det‖ ∧
    ‖(diagOneTwo + onesGram).det‖ / ‖(diagOneTwo + I • onesGram).det‖ < 2 := by
  have hp : 0 < Real.sqrt 13 := by positivity
  rw [strict_ratio, lt_div_iff₀ hp, div_lt_iff₀ hp]
  constructor <;> nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 13)]

/- With `B = C = firstProj`, the nonzero second basis vector is in their common kernel. -/
private lemma common_kernel : ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ firstProj *ᵥ v = 0 := by
  refine ⟨![0, 1], ?_, ?_⟩
  · intro h
    have hh := congrFun h 1
    norm_num at hh
  · funext i
    fin_cases i <;> simp [firstProj, mulVec, dotProduct, Fin.sum_univ_two]

private lemma common_kernel_dets : (firstProj + firstProj).det = 0 ∧
    (firstProj + I • firstProj).det = 0 := by
  simp [firstProj, det_fin_two]

/- The factor `1` in place of the upper factor `2` would require `4 ≤ 2`. -/
private lemma not_upper_factor_one :
    let E : Matrix (Fin 2) (Fin 2) ℂ := 1
    ¬ ‖(E + E).det‖ ≤ ‖(E + I • E).det‖ := by
  dsimp only
  have hsum : ((1 : Matrix (Fin 2) (Fin 2) ℂ) + 1).det = 4 := by
    rw [det_fin_two]
    norm_num
  have hmix : ((1 : Matrix (Fin 2) (Fin 2) ℂ) + I • 1).det = 2 * I := by
    simp [det_fin_two, Matrix.smul_apply, smul_eq_mul]
    linear_combination I_mul_I
  rw [hsum, hmix, norm_mul]
  norm_num

-- Apply the general theorem to singular PSD inputs that do not commute.
example : ‖(firstProj + I • onesGram).det‖ ≤ (firstProj + onesGram).det.re ∧
    (firstProj + onesGram).det.re ≤ 2 * ‖(firstProj + I • onesGram).det‖ := by
  simpa using Matrix.det_add_I_smul_comparison firstProj_posSemidef onesGram_posSemidef

-- Odd order uses a real exponent n/2, not truncated natural-number division.
example (k : ℝ) (hk : ∀ B C : Matrix (Fin 1) (Fin 1) ℂ, B.PosSemidef → C.PosSemidef →
    (B + C).det.re ≤ k * ‖(B + I • C).det‖) : Real.sqrt 2 ≤ k := by
  simpa using Matrix.sqrt_two_pow_le_det_comparison_factor (Fin 1) k hk

end AccretiveDet.Examples
