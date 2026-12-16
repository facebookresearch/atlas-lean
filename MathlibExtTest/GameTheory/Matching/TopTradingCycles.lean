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
  have h : threeAgentMarket.ttcRounds ≤ Nat.card (Fin 3) :=
    Nat.sInf_le threeAgentMarket.ttcRemaining_natCard
  simpa using h

/-- No agent of the three-agent market remains after three rounds. -/
example : threeAgentMarket.ttcRemaining 3 = ∅ := by
  simpa using threeAgentMarket.ttcRemaining_natCard

/-- The assignment `ttcAssign` of the three-agent market is a bijection from agents to
houses. -/
example : Function.Bijective threeAgentMarket.ttcAssign :=
  threeAgentMarket.ttcAssign_bijective

/-- The assignment unfolds to the endowment of the owner the agent points to in its round. -/
example (i : Fin 3) :
    threeAgentMarket.ttcAssign i =
      threeAgentMarket.endowment
        (threeAgentMarket.topOwner
          (threeAgentMarket.ttcRemaining (threeAgentMarket.ttcRound i)) i) :=
  rfl

/-- In the three-agent market the initial arrows are `0 → 1`, `1 → 0`, `2 → 0`. -/
theorem threeAgent_topOwner_univ :
    threeAgentMarket.topOwner Set.univ = ![1, 0, 0] := by
  funext i
  fin_cases i
  · exact threeAgentMarket.topOwner_eq 0 (Set.mem_univ 1) (by decide)
  · exact threeAgentMarket.topOwner_eq 1 (Set.mem_univ 0) (by decide)
  · exact threeAgentMarket.topOwner_eq 2 (Set.mem_univ 0) (by decide)

/-- The periodic points of the initial pointing map are exactly `0` and `1`. -/
theorem threeAgent_periodic_univ (x : Fin 3) :
    x ∈ Function.periodicPts (threeAgentMarket.topOwner Set.univ) ↔ x = 0 ∨ x = 1 := by
  have htop : threeAgentMarket.topOwner Set.univ = ![1, 0, 0] := threeAgent_topOwner_univ
  fin_cases x
  · exact ⟨fun _ => Or.inl rfl, fun _ => ⟨2, by norm_num, by
      show (threeAgentMarket.topOwner Set.univ)^[2] 0 = 0
      rw [Function.iterate_succ_apply', Function.iterate_one, htop]
      rfl⟩⟩
  · exact ⟨fun _ => Or.inr rfl, fun _ => ⟨2, by norm_num, by
      show (threeAgentMarket.topOwner Set.univ)^[2] 1 = 1
      rw [Function.iterate_succ_apply', Function.iterate_one, htop]
      rfl⟩⟩
  · constructor
    · rintro ⟨n, hn, hper⟩
      have hper' : (threeAgentMarket.topOwner Set.univ)^[n] 2 = 2 := hper
      have hstep : ∀ k, (threeAgentMarket.topOwner Set.univ)^[k + 1] 2 = 0 ∨
          (threeAgentMarket.topOwner Set.univ)^[k + 1] 2 = 1 := by
        intro k
        induction k with
        | zero => left; rw [Function.iterate_one, htop]; rfl
        | succ k ih =>
          rw [Function.iterate_succ_apply']
          rcases ih with h | h <;> rw [h, htop]
          · exact Or.inr rfl
          · exact Or.inl rfl
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
      rcases hstep k with h | h <;> rw [h] at hper' <;> exact absurd hper' (by decide)
    · intro h
      rcases h with h | h <;> exact absurd h (by decide)

/-- Only `0` and `1` are on a cycle in the first round; agent `2`'s arrow enters the
cycle without `2` being on it, so after one round exactly `{2}` remains. -/
theorem threeAgent_remaining_one : threeAgentMarket.ttcRemaining 1 = {2} := by
  have hcycle : threeAgentMarket.topCycleAgents Set.univ = {0, 1} := by
    ext x
    simp only [topCycleAgents, Set.mem_inter_iff, Set.mem_univ, true_and,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    exact threeAgent_periodic_univ x
  rw [ttcRemaining, Function.iterate_one, hcycle]
  ext x
  fin_cases x <;> simp

/-- The three-agent market takes exactly two rounds. -/
theorem threeAgent_rounds : threeAgentMarket.ttcRounds = 2 := by
  have htop2 : threeAgentMarket.topOwner {2} 2 = 2 :=
    threeAgentMarket.topOwner_eq 2 (Set.mem_singleton 2) (by
      intro k hk hne
      simp only [Set.mem_singleton_iff] at hk
      exact absurd hk hne)
  have hcycle2 : threeAgentMarket.topCycleAgents {2} = {2} := by
    ext x
    fin_cases x
    · simp [topCycleAgents]
    · simp [topCycleAgents]
    · exact ⟨fun hx => hx.1, fun _ => ⟨rfl, 1, by norm_num, by
        show (threeAgentMarket.topOwner {2})^[1] 2 = 2
        rw [Function.iterate_one, htop2]⟩⟩
  have hrem2 : threeAgentMarket.ttcRemaining 2 = ∅ := by
    have hstep : threeAgentMarket.ttcRemaining 2 =
        threeAgentMarket.ttcRemaining 1 \
          threeAgentMarket.topCycleAgents (threeAgentMarket.ttcRemaining 1) := rfl
    rw [hstep, threeAgent_remaining_one, hcycle2]
    simp
  refine le_antisymm (Nat.sInf_le hrem2) ?_
  by_contra hlt
  push Not at hlt
  interval_cases h : threeAgentMarket.ttcRounds
  · have hz := threeAgentMarket.ttcRemaining_ttcRounds
    rw [h] at hz
    simp [ttcRemaining] at hz
  · have hz := threeAgentMarket.ttcRemaining_ttcRounds
    rw [h, threeAgent_remaining_one] at hz
    simp at hz

/-- The actual trades: `0` and `1` swap houses in the first round and `2` keeps its
own house in the second, so the assignment is `(1, 0, 2)`. -/
theorem threeAgent_ttcAssign : threeAgentMarket.ttcAssign = ![1, 0, 2] := by
  have hr0 : threeAgentMarket.ttcRound 0 = 0 := by
    refine Nat.eq_zero_of_le_zero (Nat.sInf_le ?_)
    show (0 : Fin 3) ∉ threeAgentMarket.ttcRemaining 1
    rw [threeAgent_remaining_one]
    simp
  have hr1 : threeAgentMarket.ttcRound 1 = 0 := by
    refine Nat.eq_zero_of_le_zero (Nat.sInf_le ?_)
    show (1 : Fin 3) ∉ threeAgentMarket.ttcRemaining 1
    rw [threeAgent_remaining_one]
    simp
  have hr2 : threeAgentMarket.ttcRound 2 = 1 := by
    refine le_antisymm (Nat.sInf_le ?_) ?_
    · show (2 : Fin 3) ∉ threeAgentMarket.ttcRemaining (1 + 1)
      have hz := threeAgentMarket.ttcRemaining_ttcRounds
      rw [threeAgent_rounds] at hz
      rw [hz]
      simp
    · by_contra hlt
      push Not at hlt
      interval_cases h : threeAgentMarket.ttcRound 2
      have hmem := threeAgentMarket.mem_topCycleAgents_ttcRound 2
      rw [h] at hmem
      simp only [topCycleAgents, Set.mem_inter_iff] at hmem
      have hper : (2 : Fin 3) ∈
          Function.periodicPts (threeAgentMarket.topOwner Set.univ) := by
        have h2 := hmem.2
        rwa [show threeAgentMarket.ttcRemaining 0 = Set.univ from rfl] at h2
      exact absurd ((threeAgent_periodic_univ 2).mp hper) (by decide)
  funext i
  fin_cases i
  · show threeAgentMarket.ttcAssign 0 = 1
    show threeAgentMarket.endowment
        (threeAgentMarket.topOwner
          (threeAgentMarket.ttcRemaining (threeAgentMarket.ttcRound 0)) 0) = 1
    rw [hr0, show threeAgentMarket.ttcRemaining 0 = Set.univ from rfl,
      threeAgent_topOwner_univ]
    rfl
  · show threeAgentMarket.ttcAssign 1 = 0
    show threeAgentMarket.endowment
        (threeAgentMarket.topOwner
          (threeAgentMarket.ttcRemaining (threeAgentMarket.ttcRound 1)) 1) = 0
    rw [hr1, show threeAgentMarket.ttcRemaining 0 = Set.univ from rfl,
      threeAgent_topOwner_univ]
    rfl
  · show threeAgentMarket.ttcAssign 2 = 2
    show threeAgentMarket.endowment
        (threeAgentMarket.topOwner
          (threeAgentMarket.ttcRemaining (threeAgentMarket.ttcRound 2)) 2) = 2
    rw [hr2]
    rw [threeAgent_remaining_one,
      threeAgentMarket.topOwner_eq 2 (Set.mem_singleton 2) (by
        intro k hk hne
        simp only [Set.mem_singleton_iff] at hk
        exact absurd hk hne)]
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
#print axioms mem_topCycleAgents_ttcRound
#print axioms ttcRound_lt_ttcRounds
#print axioms ttcRound_ttcTrade
#print axioms ttcAssign_best
#print axioms ttcTrade_bijective
#print axioms ttcAssign_bijective
#print axioms ttcAllocation_apply
