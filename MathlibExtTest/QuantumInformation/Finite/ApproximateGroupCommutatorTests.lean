/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.QuantumInformation.Finite.ApproximateGroupCommutator
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped Matrix Matrix.Norms.L2Operator commutatorElement
open MathlibExt.QuantumInformation.Finite

namespace MathlibExtTest.QuantumInformation.Finite

private def phase : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨!![Complex.I, 0; 0, 1], Matrix.mem_unitaryGroup_iff.mpr (by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two, Complex.I_mul_I])⟩

private def swap : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨!![0, 1; 1, 0], Matrix.mem_unitaryGroup_iff.mpr (by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two])⟩

-- Conjugating a diagonal matrix by `swap` exchanges its two entries. Thus the two
-- commutators with `swap` are diag(i, -i) and diag(-i, i), in that order.
private theorem phase_commutator_sub :
    (↑⁅phase, swap⁆ : Matrix (Fin 2) (Fin 2) ℂ) - ↑⁅phase⁻¹, swap⁆ =
      Matrix.diagonal ![2 * Complex.I, -(2 * Complex.I)] := by
  simp only [commutatorElement_def, Matrix.UnitaryGroup.mul_val, inv_inv,
    Matrix.UnitaryGroup.inv_val]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [phase, swap, Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.star_apply,
      Fin.sum_univ_two] <;> ring

-- The operator norm of the diagonal difference is max(|2i|, |-2i|) = 2.
example : ‖(↑⁅phase, swap⁆ : Matrix (Fin 2) (Fin 2) ℂ) - ↑⁅phase⁻¹, swap⁆‖ = 2 := by
  rw [phase_commutator_sub, Matrix.l2_opNorm_diagonal]
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    intro i
    fin_cases i <;> simp
  · simpa using norm_le_pi_norm (![2 * Complex.I, -(2 * Complex.I)]) (0 : Fin 2)

-- Both scalar-size commutators vanish, even when one of the phases changes.
example (U V U' V' : Matrix.unitaryGroup (Fin 1) ℂ) :
    ‖(↑⁅U, V⁆ : Matrix (Fin 1) (Fin 1) ℂ) - ↑⁅U', V'⁆‖ = 0 := by
  have hcomm (A B : Matrix.unitaryGroup (Fin 1) ℂ) : ⁅A, B⁆ = 1 := by
    have hab : A * B = B * A := by
      apply Matrix.UnitaryGroup.ext
      intro i j
      fin_cases i
      fin_cases j
      simp [Matrix.mul_apply, mul_comm]
    simp [commutatorElement_def, hab, mul_assoc]
  rw [hcomm U V, hcomm U' V', sub_self, norm_zero]

-- At the upper endpoint Δ = 1 with δ = K = 1, the polynomial and scale bound
-- both evaluate to 25. The zero-dimensional space needs no nonemptiness assumption.
example :
    let U : Matrix.unitaryGroup (Fin 0) ℂ := 1
    let err := ‖(↑⁅U, U⁆ : Matrix (Fin 0) (Fin 0) ℂ) - ↑⁅U, U⁆‖
    err = 0 ∧ err < 8 * 1 * 1 + 4 * 1 * 1 ^ 2 + 8 * 1 ^ 2 + 4 * 1 ^ 3 + 1 ^ 4 ∧
      err < (8 * 1 + 4 * 1 ^ 2 + 13) * 1 * Real.sqrt 1 := by
  norm_num

private theorem unitary_sub_lt_three (A B : Matrix.unitaryGroup (Fin 2) ℂ) :
    ‖(A : Matrix (Fin 2) (Fin 2) ℂ) - ↑B‖ < 3 :=
  (norm_sub_le _ _).trans_lt (by simp [CStarRing.norm_coe_unitary]; norm_num)

-- Client: both exact and approximate pairs are noncommuting in dimension two.
example : ‖(↑⁅phase, swap⁆ : Matrix (Fin 2) (Fin 2) ℂ) - ↑⁅phase⁻¹, swap⁆‖ < 441 := by
  have h := (norm_commutatorElement_sub_lt phase swap phase⁻¹ swap 3 3
    (unitary_sub_lt_three _ _) (unitary_sub_lt_three _ _)
    (unitary_sub_lt_three 1 _) (unitary_sub_lt_three 1 _)).1
  norm_num at h
  exact h

-- Client: at Δ = 1/4 and δ = 1/2, K = 1 gives the explicit scale bound 25/8.
example :
    let U : Matrix.unitaryGroup (Fin 0) ℂ := 1
    ‖(↑⁅U, U⁆ : Matrix (Fin 0) (Fin 0) ℂ) - ↑⁅U, U⁆‖ < 25 / 8 := by
  intro U
  have hsqrt : Real.sqrt (1 / 4) = 1 / 2 := by
    rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
    norm_num
  have h := (norm_commutatorElement_sub_lt U U U U (1 / 4) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num [U]) (by norm_num [U])).2 1
    (by norm_num) (by norm_num) (by rw [hsqrt, one_mul])
  rw [hsqrt] at h
  have hbound : (8 * (1 : ℝ) + 4 * 1 ^ 2 + 13) * (1 / 4) * (1 / 2) = 25 / 8 := by norm_num
  rwa [hbound] at h

end MathlibExtTest.QuantumInformation.Finite
