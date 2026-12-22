/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.SystemsBiology.ComplexLinearInvariants
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! # Tests of complex-linear mass-action invariants and the F6P bound -/

namespace DomainsTest.Biology.SystemsBiology.ComplexLinearInvariants

open Domains.Biology.SystemsBiology.ComplexLinearInvariants

-- Independent transcription of Supplement §5.3 at k₁₈ = 2 and every other rate 1.
private def rateMatrix : Matrix (Fin 8) (Fin 14) ℝ := Matrix.of ![
  ![0, 0, 0, 1, -1, 1, 0, 1, -1, -1, 3, 0, 0, 0],
  ![0, 0, -1, 1, 0, 1, 0, 1, 0, 0, 2, -1, 0, 0],
  ![0, 0, 1, -2, 0, 0, 0, 0, 0, -1, 2, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -5, 1, 0, 0],
  ![-1, 1, 0, 1, -1, 2, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 1, -3, 0, 1, 0, 0, 2, 0, 0, 0],
  ![1, -1, -1, 1, 0, 0, 0, 2, -1, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 1, 0, -3, 1, 0, 1, -1, 0, 0]]

private theorem rateMatrix_eq : pfkRateMatrix (fun i => if i = 18 then 2 else 1) = rateMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [rateMatrix, pfkRateMatrix]

-- Independently derive the four-term invariant from three rows of the numeric system.
example (x : Fin 8 → ℝ) (hx : rateMatrix.mulVec (pfkMonomials x) = 0) :
    x 2 - x 5 - x 7 + x 3 = 0 := by
  have h₂ := congrFun hx (1 : Fin 8)
  have h₃ := congrFun hx (2 : Fin 8)
  have h₄ := congrFun hx (3 : Fin 8)
  norm_num [rateMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, pfkMonomials] at h₂ h₃ h₄
  linear_combination -h₂ - h₃ - h₄

-- Any proposed ceiling is exceeded, without changing a rate, using the exported theorem.
example (cap : ℝ) : ∃ x : Fin 8 → ℝ, (∀ i, 0 < x i) ∧ cap < x 1 ∧
    rateMatrix.mulVec (pfkMonomials x) = 0 := by
  obtain ⟨x, hpos, hf6p, hss⟩ := pfk_exists_positive_steadyState_with_f6p (le_max_left 3 (cap + 1))
  refine ⟨x, hpos, ?_, ?_⟩
  · rw [hf6p]
    exact lt_of_lt_of_le (by linarith) (le_max_right 3 (cap + 1))
  · rwa [rateMatrix_eq] at hss

-- Direct substitution in all eight balances at F2,6BP = 3, F6P = 114.
example : rateMatrix.mulVec (pfkMonomials ![3, 114, 1824, 2394, 2546, 4161, 38, 57]) = 0 := by
  funext i
  fin_cases i <;> norm_num [rateMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, pfkMonomials]

-- A strictly positive EnvZ equilibrium at unit rates. The sixth species equals the value 2/3.
example : ∃ x : Fin 9 → ℝ, (∀ i, 0 < x i) ∧ envZField (fun _ => 1) x = 0 ∧ x 5 = 2 / 3 := by
  refine ⟨![7/3, 1/3, 2/3, 2, 1, 2/3, 1, 2, 10/3], ?_, ?_, rfl⟩
  · intro i
    fin_cases i <;> norm_num
  · funext i
    fin_cases i <;> norm_num [envZField]

end DomainsTest.Biology.SystemsBiology.ComplexLinearInvariants
