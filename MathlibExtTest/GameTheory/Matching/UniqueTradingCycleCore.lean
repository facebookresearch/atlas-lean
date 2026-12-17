/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.Matching.UniqueTradingCycleCore
import MathlibExtTest.GameTheory.Matching.TradingCycleStrategyproof
import Mathlib.Tactic.FinCases

/-! In the three-agent market the strict core contains only the swap of `0` and `1`.
The cyclic rotation is a distinct allocation in the weak core. -/

namespace MathlibExtTest.GameTheory.Matching.UniqueTradingCycleCore
open MathlibExt.GameTheory.Matching MathlibExt.GameTheory.Matching.HousingMarket

private abbrev swap01 := Equiv.swap (0 : Fin 3) 1

private theorem ttc_eq_swap : threeAgentMarket.ttcAllocation = swap01 := by
  apply Equiv.ext
  intro i
  obtain ⟨h0, h1, h2⟩ := ThreeAgent.ttcAllocation_values
  fin_cases i
  · exact h0.trans (by decide)
  · exact h1.trans (by decide)
  · exact h2.trans (by decide)

example : threeAgentMarket.strictCore = {swap01} := by
  ext v
  rw [Set.mem_singleton_iff]
  constructor
  · intro hv
    exact (threeAgentMarket.eq_ttcAllocation_of_mem_strictCore hv).trans ttc_eq_swap
  · rintro rfl
    rw [← ttc_eq_swap]
    exact threeAgentMarket.ttcAllocation_mem_strictCore

example : swap01 ∈ threeAgentMarket.weakCore ∧ finRotate 3 ∈ threeAgentMarket.weakCore ∧
    finRotate 3 ≠ swap01 := by
  refine ⟨ttc_eq_swap ▸ threeAgentMarket.ttcAllocation_mem_weakCore,
    rotation_mem_weakCore_diff_strictCore.1, ?_⟩
  intro h
  apply rotation_mem_weakCore_diff_strictCore.2
  rw [h, ← ttc_eq_swap]
  exact threeAgentMarket.ttcAllocation_mem_strictCore

end MathlibExtTest.GameTheory.Matching.UniqueTradingCycleCore
