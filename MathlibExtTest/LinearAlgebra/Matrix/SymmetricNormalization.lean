/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.SymmetricNormalization
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Tests for the symmetric normalization of a positive matrix: an exact `2 × 2` normalization
and its stationary unit vector, the eigenvalue dichotomy on a concrete eigenvector, and a
nonnegative matrix showing that the dichotomy needs positive entries. -/

@[expose] public section

open Matrix Finset

namespace MathlibExtTest.LinearAlgebra.Matrix.SymmetricNormalization

/-- The positive symmetric matrix `[[2, 1], [1, 2]]`, with row sums `3`. -/
def H : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]

theorem H_pos (x y : Fin 2) : 0 < H x y := by
  fin_cases x <;> fin_cases y <;> norm_num [H]

theorem sqrt_three_inv_mul (a : ℝ) : (√3)⁻¹ * a * (√3)⁻¹ = a / 3 := by
  rw [mul_right_comm, ← mul_inv, Real.mul_self_sqrt (by norm_num), div_eq_inv_mul]

theorem sqrt_three_inv_mul_self : (√3)⁻¹ * (√3)⁻¹ = (1 / 3 : ℝ) := by
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num), one_div]

/-- `D^{-1/2} H D^{-1/2} = H / 3`. -/
theorem symmetricNormalization_H : symmetricNormalization H = !![2 / 3, 1 / 3; 1 / 3, 2 / 3] := by
  ext x y
  fin_cases x <;> fin_cases y <;>
  · simp only [symmetricNormalization_apply, H, Fin.sum_univ_two]
    norm_num [sqrt_three_inv_mul, sqrt_three_inv_mul_self]

/-- The stationary unit vector `√d / ‖√d‖₂ = (1/√2, 1/√2)`. -/
theorem sqrtRowSumUnit_H (x : Fin 2) : sqrtRowSumUnit H x = (√2)⁻¹ := by
  have h3 : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
  fin_cases x <;>
  · simp only [sqrtRowSumUnit, H, Fin.sum_univ_two]
    norm_num
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.sqrt_mul zero_le_two, div_mul_cancel_right₀ h3.ne']

example : sqrtRowSumUnit H ⬝ᵥ sqrtRowSumUnit H = 1 :=
  sqrtRowSumUnit_dotProduct_self H_pos

example : symmetricNormalization H *ᵥ sqrtRowSumUnit H = sqrtRowSumUnit H :=
  symmetricNormalization_mulVec_sqrtRowSumUnit H_pos

/-- `(1, -1)` is an eigenvector of `D^{-1/2} H D^{-1/2}` for the eigenvalue `1/3`. -/
theorem mulVec_one_neg_one :
    symmetricNormalization H *ᵥ ![1, -1] = (1 / 3 : ℝ) • ![1, -1] := by
  rw [symmetricNormalization_H]
  ext x
  fin_cases x <;> norm_num [mulVec, dotProduct, Fin.sum_univ_two]

/-- The dichotomy places the eigenvalue `1/3` of `(1, -1)` in `(-1, 1)`: it is not `1`. -/
example : |(1 / 3 : ℝ)| < 1 := by
  rcases eq_smul_sqrtRowSumUnit_or_abs_lt_one H_pos mulVec_one_neg_one
      (fun h => by simpa using congrFun h 0) with ⟨h, -⟩ | h
  · norm_num at h
  · exact h

/-- **Positive entries are needed.** For the nonnegative symmetric matrix `[[0, 1], [1, 0]]`
(row sums `1`), the vector `(1, -1)` is an eigenvector of the symmetric normalization for the
eigenvalue `-1`: it is not a multiple of the square-root row-sum vector `(1, 1)`, and `|-1| = 1`,
so the conclusion of `eq_one_and_eq_smul_sqrt_or_abs_lt_one` fails. -/
example :
    let H₀ : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    symmetricNormalization H₀ *ᵥ ![1, -1] = (-1 : ℝ) • ![1, -1] ∧
      ¬ (((-1 : ℝ) = 1 ∧ ∃ c : ℝ, ![1, -1] = c • fun x => √(∑ z, H₀ x z)) ∨ |(-1 : ℝ)| < 1) := by
  intro H₀
  refine ⟨?_, ?_⟩
  · ext x
    fin_cases x <;> simp [H₀, mulVec, dotProduct, Fin.sum_univ_two]
  · rintro (⟨h, -⟩ | h)
    · norm_num at h
    · norm_num at h

/-- **Positive entries are needed in the row-stochastic dichotomy.** The permutation matrix
`[[0, 1], [1, 0]]` is row-stochastic with nonnegative entries, and `(1, -1)` is an eigenvector for
the eigenvalue `-1`. -/
example :
    (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![1, -1] = (-1 : ℝ) • ![1, -1] := by
  ext x
  fin_cases x <;> simp [mulVec, dotProduct, Fin.sum_univ_two]

/-- The row-stochastic dichotomy on a positive matrix: an eigenvector of
`[[3/4, 1/4], [1/4, 3/4]]` for the eigenvalue `1/2`. -/
example : |(1 / 2 : ℝ)| < 1 := by
  have hK : (!![3 / 4, 1 / 4; 1 / 4, 3 / 4] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![1, -1] =
      (1 / 2 : ℝ) • ![1, -1] := by
    ext x
    fin_cases x <;> norm_num [mulVec, dotProduct, Fin.sum_univ_two]
  rcases eq_one_and_forall_eq_or_abs_lt_one
      (fun x y => by fin_cases x <;> fin_cases y <;> norm_num)
      (fun x => by fin_cases x <;> norm_num [Fin.sum_univ_two]) hK
      (fun h => by simpa using congrFun h 0) with ⟨h, -⟩ | h
  · norm_num at h
  · exact h

end MathlibExtTest.LinearAlgebra.Matrix.SymmetricNormalization
