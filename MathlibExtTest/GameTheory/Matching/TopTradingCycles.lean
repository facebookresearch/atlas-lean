/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.Matching.TopTradingCycles

import Mathlib.Tactic

open MathlibExt.GameTheory.Matching MathlibExt.GameTheory.Matching.HousingMarket

/-- The TTC allocation has the allocation type of main's cores, so the successor
statements (strict-core membership and uniqueness, weak-core membership) typecheck. -/
example {A H : Type*} [Finite A] [Nonempty A] (M : HousingMarket A H) : Prop :=
  M.ttcAllocation ∈ M.strictCore ∧ M.ttcAllocation ∈ M.weakCore ∧
    ∀ x ∈ M.strictCore, x = M.ttcAllocation

/-- The definitions instantiate on main's three-agent market, and it runs for at most
three rounds. -/
example : threeAgentMarket.ttcRounds ≤ 3 := by
  simpa using threeAgentMarket.ttcRounds_le

/-- No agent of the three-agent market remains after three rounds. -/
example : threeAgentMarket.ttcRemaining 3 = ∅ := by
  simpa using threeAgentMarket.ttcRemaining_natCard

/-- The TTC allocation of the three-agent market is the assignment `ttcAssign`, a
bijection from agents to houses. -/
example : Function.Bijective threeAgentMarket.ttcAssign :=
  threeAgentMarket.ttcAssign_bijective

/-- Every agent leaves on a top trading cycle in its round, receiving its favorite
house among those still present. -/
example (i : Fin 3) :
    threeAgentMarket.ttcAssign i =
      threeAgentMarket.endowment
        (threeAgentMarket.topOwner
          (threeAgentMarket.ttcRemaining (threeAgentMarket.ttcRound i)) i) :=
  rfl

#print axioms topOwner_mem
#print axioms topOwner_best
#print axioms topOwner_eq
#print axioms topCycleAgents_nonempty
#print axioms bijOn_topOwner_topCycleAgents
#print axioms ttcRemaining_succ
#print axioms ttcRemaining_succ_ssubset
#print axioms ttcRemaining_natCard
#print axioms ttcRemaining_ttcRounds
#print axioms ttcRemaining_nonempty_of_lt_ttcRounds
#print axioms ttcRounds_le
#print axioms mem_topCycleAgents_ttcRound
#print axioms ttcRound_lt_ttcRounds
#print axioms ttcRound_ttcTrade
#print axioms ttcAssign_best
#print axioms ttcTrade_bijective
#print axioms ttcAssign_bijective
#print axioms ttcAllocation_apply
