/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.ZeroDeterminantStrategyMarginals
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for the singular own-score strategy

At `(R, S, T, P) = (3, 0, 5, 1)`, the singular strategy has the zero adjusted
column. The feasible strategy `(1, 1, 1/2, 0)` cannot have an adjusted column
of the form `α S_X + γ 1`: its first and last entries would force both
coefficients to be zero, contrary to its third entry.
-/

open WantedExt.Biology.Ecology.ZeroDeterminantStrategyWanted
open Domains.Biology.Ecology.ZeroDeterminantStrategyDotProductEqDivPdDet
open Domains.Biology.Ecology.ZeroDeterminantStrategyMarginals

namespace DomainsTest.Biology.Ecology.ZeroDeterminantStrategyOwnScoreSingular

private theorem concrete_columns :
    IsStrategy ![1, 1, 0, 0] ∧ IsStrategy ![1, 1, 1 / 2, 0] ∧
      pTilde ![1, 1, 0, 0] = ![0, 0, 0, 0] ∧
      pTilde ![1, 1, 1 / 2, 0] = ![0, 0, 1 / 2, 0] := by
  have adjusted (p : Fin 4 → ℝ) : pTilde p = ![-1 + p 0, -1 + p 1, p 2, p 3] := by
    funext i
    fin_cases i
    · exact pTilde_apply_of_lt_two p 0 (by decide)
    · exact pTilde_apply_of_lt_two p 1 (by decide)
    · exact pTilde_apply_of_two_le p 2 (by decide)
    · exact pTilde_apply_of_two_le p 3 (by decide)
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply isStrategy_iff_bounds.mpr
    constructor <;> intro i <;> fin_cases i <;> norm_num
  · apply isStrategy_iff_bounds.mpr
    constructor <;> intro i <;> fin_cases i <;> norm_num
  · rw [adjusted]
    funext i
    fin_cases i <;> norm_num
  · rw [adjusted]
    funext i
    fin_cases i <;> norm_num

private theorem singular_representation :
    pTilde ![1, 1, 0, 0] = fun i => (0 : ℝ) * payoffX 3 0 5 1 i + 0 := by
  rw [concrete_columns.2.2.1]
  funext i
  fin_cases i <;> norm_num

example : IsStrategy ![1, 1, 1 / 2, 0] ∧
    ¬ ∃ α γ : ℝ, pTilde ![1, 1, 1 / 2, 0] = fun i => α * payoffX 3 0 5 1 i + γ := by
  refine ⟨concrete_columns.2.1, ?_⟩
  rw [concrete_columns.2.2.2]
  rintro ⟨α, γ, h⟩
  have hcc := congrFun h (0 : Fin 4)
  have hdc := congrFun h (2 : Fin 4)
  have hdd := congrFun h (3 : Fin 4)
  norm_num [payoffX_apply_zero] at hcc
  norm_num [payoffX_apply_two] at hdc
  norm_num [payoffX_apply_three] at hdd
  linarith only [hcc, hdc, hdd]

example : (0 : ℝ) = 0 ∧ (![1, 1, 0, 0] : Fin 4 → ℝ) = ![1, 1, 0, 0] :=
  own_score_singular (R := 3) (S := 0) (T := 5) (P := 1)
    (by norm_num) (by norm_num) (by norm_num) concrete_columns.1 singular_representation

end DomainsTest.Biology.Ecology.ZeroDeterminantStrategyOwnScoreSingular
