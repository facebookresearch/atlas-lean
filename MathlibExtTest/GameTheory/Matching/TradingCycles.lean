/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.Matching.TradingCycles
import MathlibExt.GameTheory.Matching.StableMechanism
import Mathlib.Tactic.FinCases

/-!
# Tests for trading-cycles mechanisms

Two agents, `0` and `1`, and three houses, `0`, `1` and `2`. In the structure of control rights
`brokerRights`, at the empty submatching agent `0` brokers house `0` and agent `1` owns houses `1`
and `2`; at a submatching with one unmatched agent, that agent owns every unmatched house.

* The structure is consistent, so it gives a trading-cycles mechanism.
* When both agents rank house `0` first, then house `1`, then house `2`, the broker `0` points to
  house `1`, his favorite owned house, agent `1` points to house `0`, and they trade in the first
  round: agent `0` receives house `1` and agent `1` house `0`.
* A structure in which two houses are brokered at the empty submatching is not consistent (R1).
* The literal reading of R6, without `i' ≠ i`, fails for this consistent structure: agent `1`
  owns house `1` at the empty submatching and still controls it there, but cannot own it once
  matched with it.

With three agents and four houses, where R5 and R6 can bind:

* in `noInheritance`, agents `0`, `1` and `2` own houses `0` and `3`, `1` and `2` while unmatched,
  and the houses of a matched agent go to the last unmatched agent; R6 fails, since when agent `0`
  is matched with agent `1`'s house `1`, house `0` goes to agent `2` rather than agent `1`;
* in `lostBrokerage`, agent `0` brokers house `0` at the empty submatching and owns it at the
  other submatchings where he is unmatched, while agents `1` and `2` own houses `1` and `3` and
  house `2`; R5 fails, since once agent `2` is matched, agent `0` no longer brokers house `0` and
  agent `1`, who owns house `1` at the empty submatching, does not own house `0`.

With one agent and two houses, the mechanism giving the agent her less preferred house is neither
Pareto efficient nor group strategy-proof.
-/

namespace MathlibExtTest.GameTheory.Matching.TradingCycles

open MathlibExt.Order MathlibExt.GameTheory.Matching.HouseAllocation
open MathlibExt.GameTheory.Matching.StableMechanism (rankOrder rank3)

-- The structure of control rights described in the module docstring.
def brokerRights : ControlRights (Fin 2) (Fin 3) where
  controller σ h := if σ 0 = none ∧ σ 1 = none then (if h = 0 then 0 else 1)
    else if σ 0 = none then 0 else 1
  kind σ h := if σ 0 = none ∧ σ 1 = none ∧ h = 0 then .brokerage else .ownership
  controller_unmatched σ _ hσ h _ := by
    obtain ⟨i, hi⟩ := hσ
    split_ifs with h1 h2 h3
    · exact h1.1
    · exact h1.2
    · exact h3
    · fin_cases i
      · exact absurd hi h3
      · exact hi

-- In a two-agent market, a submatching strictly extended by one with an unmatched agent `j` is
-- empty, and every agent other than `j` is matched in the extension.
theorem two_agents_extends {α : Type*} {σ σ' : Fin 2 → Option α} (hext : Extends σ σ')
    (hne : σ ≠ σ') {j : Fin 2} (hj : σ' j = none) :
    (∀ k, σ k = none) ∧ ∀ k, k ≠ j → σ' k ≠ none := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hne
  have hσk : σ k = none := by
    cases h : σ k with
    | none => rfl
    | some y => exact absurd ((hext k y h).symm ▸ h) hk
  have hσ'k : σ' k ≠ none := fun h => hk (hσk.trans h.symm)
  have hjk : j ≠ k := fun e => hσ'k (e ▸ hj)
  have hσj : σ j = none := by
    cases h : σ j with
    | none => rfl
    | some y => exact absurd (hext j y h) (by rw [hj]; simp)
  refine ⟨fun k' => ?_, fun k' hk' => ?_⟩
  · fin_cases j <;> fin_cases k <;> fin_cases k' <;> simp_all
  · fin_cases j <;> fin_cases k <;> fin_cases k' <;> simp_all

-- The controller and the kind of control at a submatching where agent `0` is matched.
theorem brokerRights_of_ne_none {σ : Fin 2 → Option (Fin 3)} (h0 : σ 0 ≠ none) (h : Fin 3) :
    brokerRights.controller σ h = 1 ∧ brokerRights.kind σ h = .ownership := by
  simp [brokerRights, h0]

theorem brokerRights_isConsistent : brokerRights.IsConsistent := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro σ _ _ i i' h h' hb hb'
    have hk := hb.2
    have hk' := hb'.2
    simp only [brokerRights] at hk hk'
    split_ifs at hk hk' with hc hc'
    rw [hc.2.2, hc'.2.2]
  · intro σ _ i hi hothers h hh
    refine ⟨⟨hh, ?_⟩, ?_⟩
    · fin_cases i
      · have hi0 : σ 0 = none := hi
        have h1 := hothers 1 (by decide)
        simp [brokerRights, hi0, h1]
      · have h0 := hothers 0 (by decide)
        simp [brokerRights, h0]
    · fin_cases i
      · have h1 := hothers 1 (by decide)
        simp [brokerRights, h1]
      · have h0 := hothers 0 (by decide)
        simp [brokerRights, h0]
  · intro σ _ _ i h h' hb hc
    have hk := hb.2
    have hi := hb.1.2
    have hi' := hc.2
    simp only [brokerRights] at hk hi hi'
    split_ifs at hk with hcond
    rw [hcond.2.2] at hi
    simp only [hcond.1, hcond.2.1, and_self, ↓reduceIte] at hi hi'
    rw [← hi] at hi'
    by_contra hne
    rw [hcond.2.2] at hne
    simp [hne] at hi'
  · intro σ σ' _ hext hne hσ' i h hi hh hown
    obtain ⟨j, hj⟩ := hσ'
    obtain ⟨hempty, hothers⟩ := two_agents_extends hext hne hj
    have hij : i = j := by
      by_contra hij
      exact hothers i hij hi
    subst hij
    -- At the empty submatching the owners are agent `1`, so `i = 1` and agent `0` is matched.
    have hown' := hown
    obtain ⟨⟨-, hci⟩, hki⟩ := hown'
    simp only [brokerRights, hempty, and_self, ↓reduceIte] at hci hki
    have hh0 : h ≠ 0 := by
      intro e
      simp [e] at hki
    simp only [hh0, ↓reduceIte] at hci
    subst hci
    have h0 : σ' 0 ≠ none := hothers 0 (by decide)
    obtain ⟨hc', hk'⟩ := brokerRights_of_ne_none h0 h
    refine ⟨⟨⟨hh, hc'⟩, hk'⟩, fun i' h' hb hi' _ => ?_, fun i' h' hne' hi' _ _ => ?_⟩
    · obtain ⟨⟨-, hci'⟩, hki'⟩ := hb
      simp only [brokerRights, hempty, and_self, true_and, ↓reduceIte] at hci' hki'
      split_ifs at hki' with hh'
      simp only [hh', ↓reduceIte] at hci'
      subst hci'
      exact absurd hi' h0
    · fin_cases i'
      · exact absurd hi' h0
      · exact absurd rfl hne'

-- The trading-cycles mechanism of `brokerRights`.
noncomputable def brokerMechanism : (Fin 2 → StrictTotalOrder (Fin 3)) → Fin 2 ↪ Fin 3 :=
  brokerRights.tcMechanism brokerRights_isConsistent (by simp)

theorem isTradingCyclesMechanism_brokerMechanism : IsTradingCyclesMechanism brokerMechanism :=
  brokerRights.isTradingCyclesMechanism_tcMechanism _ _

-- Both agents rank house `0` first, then house `1`, then house `2`.
def sameRanks : Fin 2 → StrictTotalOrder (Fin 3) := fun _ => rankOrder (rank3 0 1) (by decide)

theorem sameRanks_lt (i : Fin 2) (a b : Fin 3) :
    (sameRanks i).lt a b ↔ rank3 0 1 a < rank3 0 1 b :=
  Iff.rfl

-- The empty submatching.
def empty : Fin 2 → Option (Fin 3) := fun _ => none

theorem houseUnmatched_empty (h : Fin 3) : HouseUnmatched empty h := fun _ => by simp [empty]

-- At the empty submatching agent `0` brokers house `0`, and agent `1` brokers no house.
theorem brokers_empty_zero : brokerRights.Brokers empty 0 0 :=
  ⟨⟨houseUnmatched_empty 0, by simp [brokerRights, empty]⟩, by simp [brokerRights, empty]⟩

theorem not_brokers_empty_one (h : Fin 3) : ¬ brokerRights.Brokers empty 1 h := by
  rintro ⟨⟨-, hc⟩, hk⟩
  simp only [brokerRights, empty, and_self, true_and, ↓reduceIte] at hc hk
  split_ifs at hk with hh
  simp [hh] at hc

theorem target_empty_zero : brokerRights.target sameRanks empty 0 = some 1 := by
  have hb : ∃ h, brokerRights.Brokers empty 0 h := ⟨0, brokers_empty_zero⟩
  simp only [ControlRights.target, hb, ↓reduceIte]
  refine ControlRights.favorite_eq_some ⟨1, ⟨houseUnmatched_empty 1, ?_⟩, ?_⟩ fun y hy hy1 => ?_
  · simp [brokerRights, empty]
  · simp [brokerRights, empty]
  · obtain ⟨j, -, hk⟩ := hy
    have hy0 : y ≠ 0 := by
      intro e
      simp [brokerRights, empty, e] at hk
    fin_cases y
    · exact absurd rfl hy0
    · exact absurd rfl hy1
    · exact (sameRanks_lt _ _ _).2 (by decide)

theorem target_empty_one : brokerRights.target sameRanks empty 1 = some 0 := by
  have hb : ¬ ∃ h, brokerRights.Brokers empty 1 h := fun ⟨h, hb⟩ => not_brokers_empty_one h hb
  simp only [ControlRights.target, hb, ↓reduceIte]
  refine ControlRights.favorite_eq_some (houseUnmatched_empty 0) fun y _ hy0 => ?_
  fin_cases y
  · exact absurd rfl hy0
  · exact (sameRanks_lt _ _ _).2 (by decide)
  · exact (sameRanks_lt _ _ _).2 (by decide)

theorem round_empty : brokerRights.round sameRanks empty = ![some 1, some 0] := by
  have hn0 : brokerRights.next sameRanks empty 0 = 1 := by
    rw [ControlRights.next, target_empty_zero]
    simp [brokerRights, empty]
  have hn1 : brokerRights.next sameRanks empty 1 = 0 := by
    rw [ControlRights.next, target_empty_one]
    simp [brokerRights, empty]
  have hper : ∀ i, i ∈ brokerRights.cycleAgents sameRanks empty := by
    intro i
    refine ⟨rfl, Function.mk_mem_periodicPts (n := 2) (by decide) ?_⟩
    change (brokerRights.next sameRanks empty)^[2] i = i
    fin_cases i
    · simp [hn0, hn1]
    · simp [hn0, hn1]
  funext i
  simp only [ControlRights.round, hper i, ↓reduceIte]
  fin_cases i
  · exact target_empty_zero
  · exact target_empty_one

-- The broker `0` receives house `1`, his second choice, and agent `1` receives house `0`.
theorem tcSubmatching_sameRanks :
    brokerRights.tcSubmatching sameRanks 2 = ![some 1, some 0] := by
  rw [ControlRights.tcSubmatching_succ, ControlRights.tcSubmatching_succ]
  change brokerRights.round sameRanks (brokerRights.round sameRanks empty) = _
  rw [round_empty]
  funext i
  fin_cases i
  · exact brokerRights.round_eq_of_ne_none (by simp)
  · exact brokerRights.round_eq_of_ne_none (by simp)

theorem brokerMechanism_sameRanks : brokerMechanism sameRanks 0 = 1 ∧
    brokerMechanism sameRanks 1 = 0 := by
  have h := isTradingCyclesMechanism_brokerMechanism
  have hspec : ∀ i, brokerRights.tcSubmatching sameRanks 2 i = some (brokerMechanism sameRanks i) :=
    (brokerRights.exists_tcSubmatching_card_eq_some brokerRights_isConsistent (by simp)
      sameRanks · |>.choose_spec)
  rw [tcSubmatching_sameRanks] at hspec
  exact ⟨(Option.some.inj (hspec 0)).symm, (Option.some.inj (hspec 1)).symm⟩

-- A structure in which agents `0` and `1` broker houses `0` and `1` at the empty submatching.
def twoBrokers : ControlRights (Fin 2) (Fin 3) where
  controller σ h := if σ 0 = none ∧ σ 1 = none then (if h = 0 then 0 else 1)
    else if σ 0 = none then 0 else 1
  kind σ h := if σ 0 = none ∧ σ 1 = none ∧ h ≠ 2 then .brokerage else .ownership
  controller_unmatched := brokerRights.controller_unmatched

theorem not_isConsistent_twoBrokers : ¬ twoBrokers.IsConsistent := by
  intro hcons
  have hσ : IsSubmatching empty := fun i j h hi => by simp [empty] at hi
  have h01 := hcons.1 empty hσ ⟨0, rfl⟩ 0 1 0 1
    ⟨⟨houseUnmatched_empty 0, by simp [twoBrokers, empty]⟩, by simp [twoBrokers, empty]⟩
    ⟨⟨houseUnmatched_empty 1, by simp [twoBrokers, empty]⟩, by simp [twoBrokers, empty]⟩
  exact absurd h01 (by decide)

-- Requirement R6 as literally stated, without `i' ≠ i`.
def LiteralR6 (cr : ControlRights (Fin 2) (Fin 3)) : Prop :=
  ∀ σ σ', IsSubmatching σ' → Extends σ σ' → σ ≠ σ' → (∃ j, σ' j = none) →
    ∀ i h, σ' i = none → HouseUnmatched σ' h → cr.Owns σ i h →
      ∀ i' h', σ' i' = none → HouseUnmatched σ' h' → cr.Controls σ i' h' →
        cr.Owns (Function.update σ i (some h')) i' h

theorem not_literalR6_brokerRights : ¬ LiteralR6 brokerRights := by
  intro hR6
  have hσ' : IsSubmatching (![some 2, none] : Fin 2 → Option (Fin 3)) := by
    intro i j h hi hj
    fin_cases i <;> fin_cases j <;> simp_all
  have hext : Extends empty ![some 2, none] := fun i h hi => by simp [empty] at hi
  have hne : empty ≠ ![some 2, none] := fun e => by
    have := congrFun e 0
    simp [empty] at this
  have hh1 : HouseUnmatched (![some 2, none] : Fin 2 → Option (Fin 3)) 1 := by
    intro i
    fin_cases i <;> simp
  have hown : brokerRights.Owns empty 1 1 :=
    ⟨⟨houseUnmatched_empty 1, by simp [brokerRights, empty]⟩, by simp [brokerRights, empty]⟩
  have h := hR6 empty ![some 2, none] hσ' hext hne ⟨1, rfl⟩ 1 1 rfl hh1 hown 1 1 rfl hh1 hown.1
  exact h.1.1 1 (by simp)

/-! ### Three agents: R5 and R6 -/

-- The agent who owns house `h` while unmatched: houses `0` and `3` are agent `0`'s.
def endowment : Fin 4 → Fin 3 := ![0, 1, 2, 0]

-- The last unmatched agent, when some agent is unmatched.
def lastUnmatched (σ : Fin 3 → Option (Fin 4)) : Fin 3 :=
  if σ 2 = none then 2 else if σ 1 = none then 1 else 0

theorem lastUnmatched_unmatched {σ : Fin 3 → Option (Fin 4)} (h : ∃ i, σ i = none) :
    σ (lastUnmatched σ) = none := by
  obtain ⟨i, hi⟩ := h
  unfold lastUnmatched
  split_ifs with h2 h1
  · exact h2
  · exact h1
  · fin_cases i
    · exact hi
    · exact absurd hi h1
    · exact absurd hi h2

-- Each house is owned by its endowed agent while unmatched, and otherwise by the last unmatched
-- agent: no agent inherits the houses of the agent who takes her house.
def noInheritance : ControlRights (Fin 3) (Fin 4) where
  controller σ h := if σ (endowment h) = none then endowment h else lastUnmatched σ
  kind _ _ := .ownership
  controller_unmatched σ _ hσ h _ := by
    split_ifs with he
    · exact he
    · exact lastUnmatched_unmatched hσ

-- The empty submatching of the three-agent market.
def empty3 : Fin 3 → Option (Fin 4) := fun _ => none

theorem isSubmatching_update_empty3 (i : Fin 3) (h : Fin 4) :
    IsSubmatching (Function.update empty3 i (some h)) := by
  intro j k g hj hk
  by_cases hji : j = i
  · by_cases hki : k = i
    · rw [hji, hki]
    · rw [Function.update_of_ne hki] at hk
      simp [empty3] at hk
  · rw [Function.update_of_ne hji] at hj
    simp [empty3] at hj

-- R6 fails for `noInheritance`.
theorem not_isConsistent_noInheritance : ¬ noInheritance.IsConsistent := by
  intro hcons
  -- `σ` is empty and `σ'` matches agent `2` with house `3`.
  set σ' := Function.update empty3 2 (some 3) with hσ'
  have hext : Extends empty3 σ' := fun i h hi => by simp [empty3] at hi
  have hne : empty3 ≠ σ' := fun e => by
    have := congrFun e 2
    simp [hσ', empty3] at this
  have hu0 : σ' 0 = none := by simp [hσ', empty3]
  have hu1 : σ' 1 = none := by simp [hσ', empty3]
  have hh (h : Fin 4) (h3 : h ≠ 3) : HouseUnmatched σ' h := by
    intro i
    by_cases hi : i = 2
    · subst hi
      simp [hσ', h3.symm]
    · simp [hσ', empty3, hi]
  have hown : noInheritance.Owns empty3 0 0 :=
    ⟨⟨fun i => by simp [empty3], by simp [noInheritance, empty3, endowment]⟩, rfl⟩
  have hctrl : noInheritance.Controls empty3 1 1 :=
    ⟨fun i => by simp [empty3], by simp [noInheritance, empty3, endowment]⟩
  have h6 := (hcons.2.2.2 empty3 σ' (isSubmatching_update_empty3 2 3) hext hne ⟨0, hu0⟩ 0 0 hu0
    (hh 0 (by decide)) hown).2.2 1 1 (by decide) hu1 (hh 1 (by decide)) hctrl
  have hc := h6.1.2
  simp [noInheritance, endowment, empty3, lastUnmatched] at hc

-- The agent who controls house `h` while unmatched, in `lostBrokerage`: houses `1` and `3` are
-- agent `1`'s.
def brokerEndowment : Fin 4 → Fin 3 := ![0, 1, 2, 1]

-- Agent `0` brokers house `0` at the empty submatching and owns it at every other submatching
-- where he is unmatched; the other houses are owned by their endowed agents while unmatched.
def lostBrokerage : ControlRights (Fin 3) (Fin 4) where
  controller σ h := if σ (brokerEndowment h) = none then brokerEndowment h else lastUnmatched σ
  kind σ h := if σ = empty3 ∧ h = 0 then .brokerage else .ownership
  controller_unmatched σ _ hσ h _ := by
    split_ifs with he
    · exact he
    · exact lastUnmatched_unmatched hσ

-- R5 fails for `lostBrokerage`.
theorem not_isConsistent_lostBrokerage : ¬ lostBrokerage.IsConsistent := by
  intro hcons
  set σ' := Function.update empty3 2 (some 2) with hσ'
  have hext : Extends empty3 σ' := fun i h hi => by simp [empty3] at hi
  have hne : empty3 ≠ σ' := fun e => by
    have := congrFun e 2
    simp [hσ', empty3] at this
  have hu0 : σ' 0 = none := by simp [hσ', empty3]
  have hu1 : σ' 1 = none := by simp [hσ', empty3]
  have hh (h : Fin 4) (h2 : h ≠ 2) : HouseUnmatched σ' h := by
    intro i
    by_cases hi : i = 2
    · subst hi
      simp [hσ', h2.symm]
    · simp [hσ', empty3, hi]
  have hσ'ne : σ' ≠ empty3 := fun e => hne e.symm
  have hown : lostBrokerage.Owns empty3 1 1 :=
    ⟨⟨fun i => by simp [empty3], by simp [lostBrokerage, empty3, brokerEndowment]⟩,
      by simp [lostBrokerage]⟩
  have hbr : lostBrokerage.Brokers empty3 0 0 :=
    ⟨⟨fun i => by simp [empty3], by simp [lostBrokerage, empty3, brokerEndowment]⟩,
      by simp [lostBrokerage]⟩
  have h5 := (hcons.2.2.2 empty3 σ' (isSubmatching_update_empty3 2 2) hext hne ⟨0, hu0⟩ 1 1 hu1
    (hh 1 (by decide)) hown).2.1 0 0 hbr hu0 (hh 0 (by decide))
  rcases h5 with h5 | h5
  · have hk := h5.2
    simp [lostBrokerage, hσ'ne] at hk
  · have hc := h5.1.2
    simp [lostBrokerage, brokerEndowment, hσ', empty3] at hc

/-! ### Pareto efficiency and group strategy-proofness -/

-- The embedding of one agent sending her to house `h`.
def single (h : Fin 2) : Fin 1 ↪ Fin 2 := ⟨fun _ => h, fun a b _ => Subsingleton.elim a b⟩

-- The preference ranking house `0` above house `1`, and the reverse.
def prefer0 : StrictTotalOrder (Fin 2) := rankOrder (fun h => (h : ℕ)) Fin.val_injective
def prefer1 : StrictTotalOrder (Fin 2) := rankOrder (fun h => 1 - (h : ℕ)) (by decide)

open Classical in
-- The mechanism giving the agent her less preferred house.
noncomputable def worst (P : Fin 1 → StrictTotalOrder (Fin 2)) : Fin 1 ↪ Fin 2 :=
  if (P 0).lt 0 1 then single 1 else single 0

-- It is not Pareto efficient: when she prefers house `0`, giving her house `0` is better.
theorem not_isParetoEfficient_worst : ¬ IsParetoEfficient worst := by
  intro h
  have hlt : prefer0.lt 0 1 := show (0 : ℕ) < 1 from Nat.zero_lt_one
  have hw : worst (fun _ => prefer0) = single 1 := by simp [worst, hlt]
  refine h (fun _ => prefer0) ⟨single 0, fun i => Or.inr ?_, 0, ?_⟩
  · rw [hw]
    exact hlt
  · rw [hw]
    exact hlt

-- It is not group strategy-proof: when she prefers house `0`, reporting the reverse preference
-- gives her house `0`.
theorem not_isGroupStrategyProof_worst : ¬ IsGroupStrategyProof worst := by
  intro h
  have h0 : prefer0.lt 0 1 := show (0 : ℕ) < 1 from Nat.zero_lt_one
  have h1 : ¬ prefer1.lt 0 1 := show ¬ (1 - 0 : ℕ) < 1 - 1 by decide
  have hw0 : worst (fun _ => prefer0) = single 1 := by simp [worst, h0]
  have hw1 : worst (fun _ => prefer1) = single 0 := by simp [worst, h1]
  refine h (fun _ => prefer0) (fun _ => prefer1) Set.univ ⟨fun i _ => Or.inr ?_, 0,
    Set.mem_univ _, ?_⟩ <;>
  · simp only [Set.mem_univ, ↓reduceIte]
    rw [hw1, hw0]
    exact h0

end MathlibExtTest.GameTheory.Matching.TradingCycles
