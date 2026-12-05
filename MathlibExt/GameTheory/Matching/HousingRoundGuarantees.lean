/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.Matching.TradingCycleStrategyproof

/-! How the first round and singleton coalitions constrain housing allocations. -/

@[expose] public section

namespace MathlibExt.GameTheory.Matching.HousingMarket
open Function

/-- With strict housing preferences, an agent on a first-round top trading cycle strictly prefers
its TTC house to every other house. -/
theorem ttcAllocation_best_of_mem_topCycleAgents_zero
    {A H : Type*} [Finite A] [Nonempty A] (N : HousingMarket A H) {i : A}
    (hi : i ∈ N.topCycleAgents (N.ttcRemaining 0)) (h : H) (hne : h ≠ N.ttcAllocation i) :
    (N.pref i).lt (N.ttcAllocation i) h := by
  have hr : N.ttcRound i = 0 := N.ttcRound_eq_of_mem_topCycleAgents hi
  have hj : N.endowment.symm h ∈ N.ttcRemaining (N.ttcRound i) := by
    rw [hr]
    exact Set.mem_univ _
  have hne' : N.endowment.symm h ≠ N.ttcTrade i := fun e => hne (by
    rw [N.ttcAllocation_apply]
    change h = N.endowment (N.ttcTrade i)
    rw [← e, Equiv.apply_symm_apply])
  have hbest := (N.ttcAssign_best i hj hne').1
  rw [Equiv.apply_symm_apply] at hbest
  rw [N.ttcAllocation_apply]
  exact hbest


/-- No singleton coalition weakly blocks the endowment allocation: its only available house is the
agent's own, so it cannot achieve the required strict improvement. -/
theorem not_weaklyBlocks_endowment_singleton
    {A H : Type*} [Finite A] [Nonempty A] (N : HousingMarket A H) (i : A) :
    ¬ N.WeaklyBlocks N.endowment {i} := by
  rintro ⟨-, σ, -, a, h⟩
  have ha : (a : A) = i := Finset.mem_singleton.mp a.property
  have hs : (σ a : A) = i := Finset.mem_singleton.mp (σ a).property
  rw [hs, ha] at h
  exact (N.pref i).irrefl _ h

end MathlibExt.GameTheory.Matching.HousingMarket
