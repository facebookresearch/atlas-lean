/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.KFibonacciLagrangeInversionLagrangeInversionFormulaAnalytic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.LinearCombination

/-!
# Tests for analytic Lagrange inversion

We specialize the formula to `f z = 1 + z` at zero and `f z = z - 1` at one,
with `g z = z ^ 2` in both cases, and identify their local solutions.

Source: Bakir Farhi, *Some Applications of the Lagrange Inversion Formula for the
k-Fibonacci Numbers*, Journal of Integer Sequences 27 (2024), Article 24.1.1, Theorem 1
(`jis-2024-24.1.1-thm-1`).
-/

namespace MathlibExtTest.NumberTheory.KFibonacciLagrangeInversionLagrangeInversionFormulaAnalytic

@[expose] public section

example : ∃ δ > 0, ∀ α : ℂ, ‖α‖ < δ →
    HasSum (fun m : ℕ => α ^ (m + 1) / ((m + 1).factorial : ℂ) *
      iteratedDeriv m (fun z => (1 + z) ^ (m + 1) * (2 * z)) 0)
      ((α / (1 - α)) ^ 2) := by
  obtain ⟨ε, hε, δ, hδ, h⟩ := MetaMathlibExt.lagrange_inversion_formula_analytic
    0 (fun z => 1 + z) (fun z => z ^ 2) (by fun_prop) (by fun_prop)
  refine ⟨min δ 1, lt_min hδ zero_lt_one, ?_⟩
  intro α hα
  have hαδ : ‖α‖ < δ := lt_of_lt_of_le hα (min_le_left _ _)
  have hα₁ : ‖α‖ < 1 := lt_of_lt_of_le hα (min_le_right _ _)
  have hne : (1 : ℂ) - α ≠ 0 := by
    intro heq
    have hαeq : α = 1 := (sub_eq_zero.mp heq).symm
    simp [hαeq] at hα₁
  obtain ⟨w, hw, _⟩ := (h α hαδ).1
  have hwα : w = α / (1 - α) := by
    apply (eq_div_iff hne).mpr
    have heq := hw.2
    simp only [zero_add] at heq
    linear_combination heq
  have hd : deriv (fun z : ℂ => z ^ 2) = fun z => 2 * z := by
    funext z
    simp
  have hs := (h α hαδ).2 w hw.1 hw.2
  simpa only [hd, hwα, zero_pow (by decide : 2 ≠ 0), sub_zero] using hs

example : ∃ ε > 0, ∃ δ > 0, ∀ α : ℂ, ‖α‖ < δ →
    (∃! w, w ∈ Metric.ball 1 ε ∧ w = 1 + α * (w - 1)) ∧
    HasSum (fun m : ℕ => α ^ (m + 1) / ((m + 1).factorial : ℂ) *
      iteratedDeriv m (fun z => (z - 1) ^ (m + 1) * (2 * z)) 1) 0 := by
  obtain ⟨ε, hε, δ, hδ, h⟩ := MetaMathlibExt.lagrange_inversion_formula_analytic
    1 (fun z => z - 1) (fun z => z ^ 2) (by fun_prop) (by fun_prop)
  refine ⟨ε, hε, δ, hδ, ?_⟩
  intro α hα
  refine ⟨(h α hα).1, ?_⟩
  have hd : deriv (fun z : ℂ => z ^ 2) = fun z => 2 * z := by
    funext z
    simp
  have hs := (h α hα).2 1 (Metric.mem_ball_self hε) (by simp)
  simpa only [hd, sub_self] using hs

end

end MathlibExtTest.NumberTheory.KFibonacciLagrangeInversionLagrangeInversionFormulaAnalytic
