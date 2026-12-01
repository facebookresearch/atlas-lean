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

namespace DomainsTest.Biology.Ecology.ZeroDeterminantStrategyOwnScoreSingular

private theorem concrete_columns :
    IsStrategy ![1, 1, 0, 0] ∧ IsStrategy ![1, 1, 1 / 2, 0] ∧
      pTilde ![1, 1, 0, 0] = ![0, 0, 0, 0] ∧
      pTilde ![1, 1, 1 / 2, 0] = ![0, 0, 1 / 2, 0] ∧
      payoffX 3 0 5 1 = ![3, 0, 5, 1] := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold IsStrategy
    intro i
    fin_cases i <;> norm_num [Set.mem_Icc]
  · unfold IsStrategy
    intro i
    fin_cases i <;> norm_num [Set.mem_Icc]
  · funext i
    fin_cases i <;> norm_num [pTilde]
  · funext i
    fin_cases i <;> norm_num [pTilde]
  · simp only [payoffX]

private theorem singular_representation :
    pTilde ![1, 1, 0, 0] = fun i => (0 : ℝ) * payoffX 3 0 5 1 i + 0 := by
  rw [concrete_columns.2.2.1, concrete_columns.2.2.2.2]
  funext i
  fin_cases i <;> norm_num

example : IsStrategy ![1, 1, 1 / 2, 0] ∧
    ¬ ∃ α γ : ℝ, pTilde ![1, 1, 1 / 2, 0] = fun i => α * payoffX 3 0 5 1 i + γ := by
  refine ⟨concrete_columns.2.1, ?_⟩
  rw [concrete_columns.2.2.2.1, concrete_columns.2.2.2.2]
  rintro ⟨α, γ, h⟩
  have hcc := congrFun h (0 : Fin 4)
  have hdc := congrFun h (2 : Fin 4)
  have hdd := congrFun h (3 : Fin 4)
  norm_num at hcc hdc hdd
  linarith only [hcc, hdc, hdd]

example : (0 : ℝ) = 0 ∧ (![1, 1, 0, 0] : Fin 4 → ℝ) = ![1, 1, 0, 0] :=
  own_score_singular (R := 3) (S := 0) (T := 5) (P := 1)
    (by norm_num) (by norm_num) (by norm_num) concrete_columns.1 singular_representation

end DomainsTest.Biology.Ecology.ZeroDeterminantStrategyOwnScoreSingular
