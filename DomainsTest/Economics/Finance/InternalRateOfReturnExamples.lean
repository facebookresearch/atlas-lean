/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Finance.InternalRateOfReturnExamples
import Mathlib.Tactic.NormNum

/-!
# Tests for cash flows with several internal rates of return

Evaluate both cash-flow streams directly, checking their sign changes, their net present values
at the proposed rates, and the exclusion of the boundary rate `-1`. A separate client uses the
characterizations to distinguish the two streams at rate `2`.
-/

namespace MathlibExtTest.Economics.Finance.InternalRateOfReturnExamples

open MathlibExt.Economics.Finance.InternalRateOfReturn

private abbrev c₁ : ℕ → ℝ := fun k => ([-1, 5, -6] : List ℝ).getD k 0
private abbrev c₂ : ℕ → ℝ := fun k => ([-1, 4, -4] : List ℝ).getD k 0

example : c₁ 0 < 0 ∧ 0 < c₁ 1 ∧ c₁ 2 < 0 ∧ c₂ 0 < 0 ∧ 0 < c₂ 1 ∧ c₂ 2 < 0 := by
  norm_num [c₁, c₂]

example : c₁ 3 = 0 ∧ c₂ 3 = 0 := by norm_num [c₁, c₂]

example : IsIRR c₁ 2 1 ∧ IsIRR c₁ 2 2 ∧ ¬ IsIRR c₁ 2 0 := by
  norm_num [c₁, isIRR_iff, npv_eq_initial_add, Finset.sum_range_succ]

example : IsIRR c₂ 2 1 ∧ npv c₂ 2 2 = -(1 / 9) := by
  norm_num [c₂, isIRR_iff, npv_eq_initial_add, Finset.sum_range_succ]

example : npv c₁ 2 (-1) = -1 ∧ npv c₂ 2 (-1) = -1 := by
  norm_num [c₁, c₂, npv_eq_initial_add, Finset.sum_range_succ]

example : ¬ IsIRR c₁ 2 (-1) ∧ ¬ IsIRR c₂ 2 (-1) := by
  simp [isIRR_iff]

example : IsIRR c₁ 2 2 ∧ ¬ IsIRR c₂ 2 2 := by
  have h := nonconventional_irr_examples 2
  exact ⟨h.1.mpr (Or.inr rfl), fun hirr => by have := h.2.1.mp hirr; norm_num at this⟩

end MathlibExtTest.Economics.Finance.InternalRateOfReturnExamples
