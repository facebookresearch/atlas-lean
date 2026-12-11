/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.ConferenceConditionNumber
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for shifted symmetric conference matrices -/

open Matrix Matrix.SignConditionNumber

private abbrev C₂ : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

-- At order two the shifted matrix is singular: the result must be infinity, not zero.
example : conditionNumber (C₂ + 1) = ⊤ := by
  have h : IsSymmetricConference C₂ := by
    refine ⟨by decide, ?_, ?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> rfl
    · intro i; fin_cases i <;> rfl
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [C₂]
    · ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [C₂, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  rw [h.conditionNumber_add_one]
  norm_num [div_eq_mul_inv]

private abbrev C₆ : Matrix (Fin 6) (Fin 6) ℝ :=
  !![0, 1, 1, 1, 1, 1;
     1, 0, 1, -1, -1, 1;
     1, 1, 0, 1, -1, -1;
     1, -1, 1, 0, 1, -1;
     1, -1, -1, 1, 0, 1;
     1, 1, -1, -1, 1, 0]

-- The two absolute eigenvalues are distinct and nonzero for this order-six matrix.
example : conditionNumber (C₆ + 1) =
    ENNReal.ofReal (Real.sqrt 5 + 1) / ENNReal.ofReal (Real.sqrt 5 - 1) := by
  have h : IsSymmetricConference C₆ := by
    refine ⟨by decide, ?_, ?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> rfl
    · intro i; fin_cases i <;> rfl
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [C₆]
    · ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [C₆, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]
  rw [h.conditionNumber_add_one]
  norm_num
