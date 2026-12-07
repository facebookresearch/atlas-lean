/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Normed.Algebra.OperatorSplittingError
import Mathlib.LinearAlgebra.Matrix.Notation

/-! Concrete matrix checks for the local and grid error API. -/

noncomputable section

open MathlibExt.Analysis.Normed.Algebra.OperatorSplittingError
open NormedSpace Matrix
open scoped Matrix.Norms.Operator

private def upper : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
private def lower : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1, 0]
private def e₀ : Fin 2 → ℝ := ![1, 0]

private lemma exp_of_square_zero (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : M * M = 0) (t : ℝ) :
    exp (t • M) = 1 + t • M := by
  have hsq : (t • M) ^ 2 = 0 := by
    rw [pow_two, smul_mul_assoc, mul_smul_comm, hM, smul_zero, smul_zero]
  rw [exp_eq_tsum ℝ]
  change (∑' n : ℕ, ((n.factorial : ℝ)⁻¹) • (t • M) ^ n) = _
  rw [tsum_eq_sum (s := Finset.range 2)]
  · simp [Finset.sum_range_succ]
  · intro k hk
    have hle : 2 ≤ k := Nat.le_of_not_gt fun h ↦ hk (Finset.mem_range.mpr h)
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hle
    simp only [pow_add, hsq, zero_mul, smul_zero]

private lemma upper_square : upper * upper = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [upper, Matrix.mul_apply, Fin.sum_univ_two]

private lemma lower_square : lower * lower = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [lower, Matrix.mul_apply, Fin.sum_univ_two]

-- These exact noncommuting actions distinguish the order of the factors and the coefficient sign.
example : lieStep upper lower 1 *ᵥ e₀ = ![2, 1] := by
  change (exp ((1 : ℝ) • upper) * exp ((1 : ℝ) • lower)) *ᵥ e₀ = _
  rw [exp_of_square_zero upper upper_square, exp_of_square_zero lower lower_square]
  funext i
  fin_cases i <;>
    norm_num [upper, lower, e₀, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.one_apply]

example : strangStep upper lower 1 *ᵥ e₀ = ![3 / 2, 1] := by
  change (exp (((1 : ℝ) / 2) • upper) * exp ((1 : ℝ) • lower) *
    exp (((1 : ℝ) / 2) • upper)) *ᵥ e₀ = _
  rw [exp_of_square_zero upper upper_square, exp_of_square_zero lower lower_square]
  funext i
  fin_cases i <;>
    norm_num [upper, lower, e₀, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.one_apply]

example : lieCoefficient upper lower *ᵥ e₀ = ![1 / 2, 0] := by
  funext i
  fin_cases i <;>
    norm_num [lieCoefficient, upper, lower, e₀, Matrix.mulVec, dotProduct, Matrix.mul_apply,
      Fin.sum_univ_two]

private lemma commutator_on_e₀ : (upper * lower - lower * upper) *ᵥ e₀ ≠ 0 := by
  intro hz
  have h := congrFun hz (0 : Fin 2)
  norm_num [upper, lower, e₀, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two] at h

example : ¬ Commute upper lower := by
  intro hc
  exact commutator_on_e₀ (by simp [hc.eq])

example : lieCoefficient upper lower ≠ 0 := by
  intro hz
  have he := (lieCoefficient_eq_zero_iff upper lower).mp hz
  exact commutator_on_e₀ (by simp [he])

example : (((-1 / 2 : ℝ) ^ 2) • lieCoefficient upper lower) *ᵥ e₀ ≠ 0 :=
  matrix_lie_term_mulVec_ne_zero upper lower e₀ (by norm_num) commutator_on_e₀

example : lieStep upper lower 0 = 1 ∧ strangStep upper lower 0 = 1 := by
  simp [lieStep, strangStep, exp_zero]

example (h : ℝ) (n : ℕ) :
    lieStep upper upper h ^ n = exp (((n : ℝ) * h) • (upper + upper)) ∧
      strangStep upper upper h ^ n = exp (((n : ℝ) * h) • (upper + upper)) :=
  grid_of_commute (Commute.refl upper) h n

example :
    ∃ C : ℝ, 0 < C ∧
      ‖lieStep upper lower (-1 / 2) - exp ((-1 / 2 : ℝ) • (upper + lower)) -
        (-1 / 2 : ℝ) ^ 2 • lieCoefficient upper lower‖ ≤ C * |(-1 / 2 : ℝ)| ^ 3 ∧
      ‖strangStep upper lower (-1 / 2) - exp ((-1 / 2 : ℝ) • (upper + lower))‖ ≤
        C * |(-1 / 2 : ℝ)| ^ 3 := by
  obtain ⟨C, hC, h⟩ := matrix_local_errors (ι := Fin 2) (‖upper‖ + ‖lower‖) (by positivity)
  exact ⟨C, hC, h upper lower (-1 / 2) le_rfl (by norm_num)⟩

example :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ n : ℕ, (n : ℝ) * h ≤ 1 →
      ‖lieStep upper lower h ^ n - exp (((n : ℝ) * h) • (upper + lower))‖ ≤ C * h ∧
        ‖strangStep upper lower h ^ n - exp (((n : ℝ) * h) • (upper + lower))‖ ≤ C * h ^ 2 := by
  obtain ⟨C, hC, h⟩ := matrix_grid_errors (ι := Fin 2) (‖upper‖ + ‖lower‖) 1
    (by positivity) (by norm_num)
  exact ⟨C, hC, fun t ht ht1 n hn => h upper lower t n le_rfl ht ht1 hn⟩

example (h : ℝ) :
    lieStep upper lower h ^ (0 : ℕ) = exp ((0 : ℝ) • (upper + lower)) ∧
      strangStep upper lower h ^ (0 : ℕ) = exp ((0 : ℝ) • (upper + lower)) := by
  simp [exp_zero]

end
