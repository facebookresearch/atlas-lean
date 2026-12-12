/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.DeNovoRiskGeneCount
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the risk-carrying fraction and the recurrence estimator
-/

namespace DomainsTest.Biology.StatisticalGenetics.DeNovoRiskGeneCount

open Domains.Biology.StatisticalGenetics.DeNovoRiskGeneCount

-- The risk-carrying fraction is the relative excess of the case rate over the control rate.
example : riskFraction 2 1 = 1 / 2 := by norm_num [riskFraction]

example (M₂ : ℝ) : riskFraction M₂ M₂ = 0 ∨ M₂ = 0 := by
  rcases eq_or_ne M₂ 0 with h | h
  · exact Or.inr h
  · exact Or.inl (by simp [riskFraction])

-- With equal numbers of cases and controls the fraction compares the variant counts directly.
example : riskFractionOfCounts 4 2 2 2 = 1 / 2 := by
  norm_num [riskFractionOfCounts, riskFraction]

-- The source's Tourette numbers: 199 variants in 674 case probands against 258 in 1,153
-- controls give a fraction of about 0.242.
example : |riskFractionOfCounts 199 674 258 1153 - 0.2421| < 0.0001 := by
  rw [riskFractionOfCounts, riskFraction]
  rw [abs_lt]
  constructor <;> norm_num

-- A draw without replacement, in proportion to the mutation probabilities, of both genes of a
-- two-gene set has probability one, whatever the order.
example (μ : Fin 2 → ℝ) (h : μ 0 + μ 1 = 1) (h₀ : μ 0 ≠ 1) (h₁ : μ 1 ≠ 1) :
    orderedDrawProb μ [0, 1] + orderedDrawProb μ [1, 0] = 1 := by
  have h0 : (1 : ℝ) - μ 0 = μ 1 := by linarith
  have h1 : (1 : ℝ) - μ 1 = μ 0 := by linarith
  have e0 : μ 0 ≠ 0 := fun h' => h₁ (by linarith)
  have e1 : μ 1 ≠ 0 := fun h' => h₀ (by linarith)
  simp only [orderedDrawProb, h0, h1]
  norm_num
  field_simp
  linarith

-- The recurrence pattern counts the genes hit a given number of times: with three variants in
-- one gene of two, that gene is hit three times and the other none.
example : recurrencePattern (fun _ : Fin 3 => (0 : Fin 2)) 3 = 1 ∧
    recurrencePattern (fun _ : Fin 3 => (0 : Fin 2)) 0 = 1 ∧
    recurrencePattern (fun _ : Fin 3 => (0 : Fin 2)) 1 = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

-- An assignment that puts a variant outside the risk set in the risk-carrying part has
-- probability zero.
example (μ : Fin 2 → ℝ) :
    assignProb μ {0} 1 1 (fun _ => 1) = 0 := by
  simp [assignProb]

-- With one risk gene, one variant and that variant carrying risk, the assignment to the risk
-- gene has probability one.
example (μ : Fin 2 → ℝ) (h : μ 0 ≠ 0) :
    assignProb μ {0} 1 1 (fun _ => 0) = 1 := by
  simp [assignProb, h]

end DomainsTest.Biology.StatisticalGenetics.DeNovoRiskGeneCount
