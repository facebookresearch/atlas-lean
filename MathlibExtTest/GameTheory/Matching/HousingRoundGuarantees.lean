/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.Matching.HousingRoundGuarantees
import MathlibExtTest.GameTheory.Matching.SixHouseTrades

/-! In the six-house market, a first-round trader gets its favorite but a later trader need not.
In the two-house market the pair, but neither singleton, can block the original endowment. -/

namespace MathlibExtTest.GameTheory.Matching.HousingRoundGuarantees
open MatchingMarketsSixHouses

example (h : Fin 6) (hh : h ≠ 1) : (M.pref 0).lt 1 h := by
  have hc : (0 : Fin 6) ∈ M.topCycleAgents (M.ttcRemaining 0) := by
    rw [remaining_zero, cycles0]
    simp
  have hne : h ≠ M.ttcAllocation 0 := by simpa only [allocation.1] using hh
  simpa only [allocation.1] using M.ttcAllocation_best_of_mem_topCycleAgents_zero hc h hne

example : ¬ ∀ h : Fin 6, h ≠ M.ttcAllocation 3 → (M.pref 3).lt (M.ttcAllocation 3) h := by
  intro hall
  have h3 := allocation.2.2.2.1
  have hne : (0 : Fin 6) ≠ M.ttcAllocation 3 := by rw [h3]; decide
  have h := hall 0 hne
  rw [h3, pref_lt_iff] at h
  exact (by decide : ¬ rk 3 4 < rk 3 0) h

example : twoMarket.WeaklyBlocks twoMarket.endowment Finset.univ ∧
    ∀ i, ¬ twoMarket.WeaklyBlocks twoMarket.endowment {i} :=
  ⟨swap_weaklyBlocks, twoMarket.not_weaklyBlocks_endowment_singleton⟩

end MathlibExtTest.GameTheory.Matching.HousingRoundGuarantees
