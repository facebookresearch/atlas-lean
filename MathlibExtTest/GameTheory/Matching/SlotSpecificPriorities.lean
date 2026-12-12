/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.Matching.SlotSpecificPriorities.SlotAssignment
import MathlibExt.GameTheory.Matching.SlotSpecificPriorities.AgentSlotMarket
import MathlibExt.GameTheory.Matching.SlotSpecificPriorities.CumulativeOffer
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Option

/-! # Tests for matching with slot-specific priorities

`agent4`, `branch4`, `q2`, `prio2`: one branch with two slots and four contracts, agent `0`
naming contracts `0` and `1`, agents `1` and `2` naming contracts `2` and `3`. The first slot ranks
`2 ≻ 0 ≻ 3 ≻ ∅ ≻ 1`, the second `1 ≻ 3 ≻ ∅ ≻ 0 ≻ 2`. From all four contracts the slots take `2`
and then `1`; contract `0` is rejected and removing it changes no slot. Without agent `0`'s
contracts the slots take `2` and `3`, and adding them leaves the first slot unchanged and gives
the second slot `1`, which it ranks above `3`.

`agent2`, `branch2`, `q1`, `pref2`, `prio1`: one branch with one slot and two agents with one
contract each, the slot ranking agent `1`'s contract above agent `0`'s. The slot-outcome giving the
slot to agent `1` is slot-stable, the one giving it to agent `0` is blocked by agent `1`, and the
one with both slot-contracts at the slot is not slot-stable.

For the incentive properties: a constant mechanism is strategy-proof and group strategy-proof,
and, with one agent and two acceptable contracts (`agentOne`, `prefOne`), the mechanism `worse`,
which gives the agent the contract it reports to like less, is not strategy-proof.
-/

namespace MathlibExtTest.GameTheory.Matching.SlotSpecificPriorities

open Finset MathlibExt.Order MathlibExt.GameTheory.Matching.SlotSpecificPriorities

-- A strict total order from an injective ranking, rank `0` at the top.
def ofRank {α : Type*} (r : α → ℕ) (hr : Function.Injective r) : StrictTotalOrder α where
  lt a b := r a < r b
  irrefl _ := lt_irrefl _
  trans h h' := h.trans h'
  total h := Nat.lt_or_gt_of_ne fun e => h (hr e)

instance {α : Type*} (r : α → ℕ) (hr : Function.Injective r) : DecidableRel (ofRank r hr).lt :=
  fun a b => inferInstanceAs (Decidable (r a < r b))

/-! ### Slot assignments of a two-slot branch -/

def agent4 : Fin 4 → Fin 3 := ![0, 0, 1, 2]

def branch4 : Fin 4 → Fin 1 := fun _ => 0

abbrev q2 : Fin 1 → ℕ := fun _ => 2

-- The rank of a contract or of the null contract at each slot.
def rank2 (b : Fin 1) (ℓ : Fin (q2 b)) : Option { x : Fin 4 // branch4 x = b } → ℕ
  | none => if ℓ.val = 0 then 3 else 2
  | some m => if ℓ.val = 0 then ![1, 4, 0, 2] m.val else ![3, 0, 4, 1] m.val

theorem rank2_injective (b : Fin 1) (ℓ : Fin (q2 b)) : Function.Injective (rank2 b ℓ) := by
  fin_cases b
  fin_cases ℓ <;> decide

abbrev prio2 (b : Fin 1) (ℓ : Fin (q2 b)) :
    StrictTotalOrder (Option { x : Fin 4 // branch4 x = b }) :=
  ofRank (rank2 b ℓ) (rank2_injective b ℓ)

def c (x : Fin 4) : Option { x : Fin 4 // branch4 x = 0 } := some ⟨x, rfl⟩

-- From all four contracts, the first slot takes `2` and the second `1`.
theorem slotAssignment_univ :
    slotAssignment agent4 branch4 q2 prio2 univ 0 = ![c 2, c 1] := by
  refine (eq_slotAssignment fun ℓ => ?_).symm
  fin_cases ℓ <;> simp only [IsSlotChoice, slotCandidates] <;> decide

-- Without agent `0`'s contracts, the first slot takes `2` and the second `3`.
theorem slotAssignment_23 :
    slotAssignment agent4 branch4 q2 prio2 {2, 3} 0 = ![c 2, c 3] := by
  refine (eq_slotAssignment fun ℓ => ?_).symm
  fin_cases ℓ <;> simp only [IsSlotChoice, slotCandidates] <;> decide

theorem branchChoice_univ : branchChoice agent4 branch4 q2 prio2 univ 0 = {1, 2} := by
  ext x
  rw [mem_branchChoice, slotAssignment_univ]
  fin_cases x <;> simp [c, Fin.exists_fin_two]

-- Contract `0` is rejected, and removing it changes no slot.
example : ∀ ℓ, slotAssignment agent4 branch4 q2 prio2 (univ.erase 0) 0 ℓ =
    slotAssignment agent4 branch4 q2 prio2 univ 0 ℓ :=
  (slotAssignment_erase_and_union 0).1 univ 0 (mem_univ 0) (by rw [branchChoice_univ]; decide)

-- Adding agent `0`'s contracts to `{2, 3}` leaves every slot weakly better off, and the second
-- slot strictly better off.
example : (∀ ℓ, slotAssignment agent4 branch4 q2 prio2 ({2, 3} ∪ {0, 1}) 0 ℓ =
      slotAssignment agent4 branch4 q2 prio2 {2, 3} 0 ℓ ∨
    (prio2 0 ℓ).lt (slotAssignment agent4 branch4 q2 prio2 ({2, 3} ∪ {0, 1}) 0 ℓ)
      (slotAssignment agent4 branch4 q2 prio2 {2, 3} 0 ℓ)) ∧
    (prio2 0 1).lt (slotAssignment agent4 branch4 q2 prio2 ({2, 3} ∪ {0, 1}) 0 1)
      (slotAssignment agent4 branch4 q2 prio2 {2, 3} 0 1) := by
  refine ⟨(slotAssignment_erase_and_union 0).2 0 {2, 3} {0, 1} (by decide) (by decide), ?_⟩
  rw [show ({2, 3} ∪ {0, 1} : Finset (Fin 4)) = univ by decide, slotAssignment_univ,
    slotAssignment_23]
  decide

/-! ### Slot-stability in a one-slot market -/

def agent2 : Fin 2 → Fin 2 := id

def branch2 : Fin 2 → Fin 1 := fun _ => 0

abbrev q1 : Fin 1 → ℕ := fun _ => 1

-- Each agent accepts its contract.
abbrev pref2 (i : Fin 2) : StrictTotalOrder (Option { x : Fin 2 // agent2 x = i }) :=
  ofRank (fun o => o.elim 1 fun _ => 0) (by fin_cases i <;> decide)

-- The slot ranks agent `1`'s contract above agent `0`'s, and both above the null contract.
abbrev prio1 (b : Fin 1) (ℓ : Fin (q1 b)) :
    StrictTotalOrder (Option { x : Fin 2 // branch2 x = b }) :=
  ofRank (fun o => o.elim 2 fun m => 1 - m.val.val) (by fin_cases b; decide)

def sc (x : Fin 2) : SlotContract branch2 q1 := ⟨x, 0⟩

-- Two slot-contracts at one slot are not slot-stable.
example : ¬ IsSlotStable agent2 branch2 q1 pref2 prio1 {sc 0, sc 1} := by
  rintro ⟨-, hslots, -⟩
  exact absurd (hslots 0 0).1 (by decide)

-- Giving the slot to agent `0` is blocked by agent `1`'s slot-contract.
example : ¬ IsSlotStable agent2 branch2 q1 pref2 prio1 {sc 0} := by
  rintro ⟨-, -, hblock⟩
  refine hblock ⟨sc 1, by decide, ?_, ?_⟩
  · rw [agentHolding_eq_none (by decide)]
    exact ⟨rfl, by decide⟩
  · rw [slotHolding_eq_some (b := branch2 (sc 1).1) (ℓ := (sc 1).2) (t := sc 0) (by simp)
      ⟨rfl, rfl⟩ (by simp)]
    exact ⟨rfl, rfl, rfl, rfl, by decide⟩

-- Giving the slot to agent `1` is slot-stable, and its projection is an outcome.
theorem isSlotStable_sc1 : IsSlotStable agent2 branch2 q1 pref2 prio1 {sc 1} := by
  refine ⟨fun i => ⟨by fin_cases i <;> decide, fun t ht hti => ?_⟩,
    fun b ℓ => ⟨by fin_cases b; fin_cases ℓ; decide, fun t ht _ => ?_⟩, ?_⟩
  · rw [mem_singleton] at ht
    subst ht
    exact ⟨hti, by subst hti; decide⟩
  · rw [mem_singleton] at ht
    subst ht
    exact ⟨Subsingleton.elim _ _, by simp [sc], by fin_cases b; fin_cases ℓ; decide⟩
  · rintro ⟨t, ht, hagent, hslot⟩
    obtain ⟨x, ℓ⟩ := t
    have hℓ : ℓ = 0 := Subsingleton.elim _ _
    subst hℓ
    obtain rfl | rfl : x = 0 ∨ x = 1 := by fin_cases x <;> simp
    · -- Agent `0` would take the slot from agent `1`, whom the slot ranks higher.
      rw [slotHolding_eq_some (b := branch2 0) (ℓ := 0) (t := sc 1) (by simp) ⟨rfl, rfl⟩
        (by simp)] at hslot
      obtain ⟨_, _, _, _, hlt⟩ := hslot
      exact absurd hlt (by simp [ofRank, sc])
    · exact ht (by simp [sc])

example : IsOutcome agent2 branch2 q1 (projection branch2 q1 {sc 1}) :=
  isOutcome_projection agent2 branch2 q1 pref2 prio1 isSlotStable_sc1

/-! ### Incentive properties -/

-- A constant mechanism is strategy-proof and group strategy-proof.
example : IsStrategyProof agent2 (fun _ => ∅) := fun P i _ _ => by
  rw [contractOf_eq_none (by simp)]
  exact (P i).irrefl _

example : IsGroupStrategyProof agent2 (fun _ => ∅) := fun P _ I' ⟨i, hi, _⟩ hall => by
  have h := hall i hi
  rw [contractOf_eq_none (by simp)] at h
  exact (P i).irrefl _ h

-- One agent with two acceptable contracts, `0` and `1`.
def agentOne : Fin 2 → Fin 1 := fun _ => 0

-- The agent ranks contract `0` above contract `1` (`true`) or the reverse (`false`).
def rankOne (top : Bool) (i : Fin 1) : Option { x : Fin 2 // agentOne x = i } → ℕ
  | none => 2
  | some m => if top then m.val.val else 1 - m.val.val

theorem rankOne_injective (top : Bool) (i : Fin 1) : Function.Injective (rankOne top i) := by
  fin_cases i
  cases top <;> decide

abbrev prefOne (top : Bool) (i : Fin 1) :
    StrictTotalOrder (Option { x : Fin 2 // agentOne x = i }) :=
  ofRank (rankOne top i) (rankOne_injective top i)

-- The mechanism gives the agent the contract it reports to like less.
noncomputable def worse
    (P : ∀ i : Fin 1, StrictTotalOrder (Option { x : Fin 2 // agentOne x = i })) :
    Finset (Fin 2) := by
  classical
  exact if (P 0).lt (some ⟨0, rfl⟩) (some ⟨1, rfl⟩) then {1} else {0}

example : ¬ IsStrategyProof agentOne worse := by
  intro h
  have hne : prefOne false 0 ≠ prefOne true 0 := fun e => by
    have := congrArg (fun o => o.lt (some ⟨0, rfl⟩) (some ⟨1, rfl⟩)) e
    simp only [prefOne, ofRank, rankOne] at this
    exact absurd this (by decide)
  refine h (prefOne true) 0 (prefOne false 0) hne ?_
  have h1 : worse (prefOne true) = {1} := by
    simp only [worse]
    exact ite_eq_left_of_eq_true _ _ (eq_true (by decide))
  have h0 : worse (Function.update (prefOne true) 0 (prefOne false 0)) = {0} := by
    simp only [worse, Function.update_self]
    exact ite_eq_right_of_eq_false _ _ (eq_false (by decide))
  rw [h1, h0, contractOf_eq_some (agent := agentOne) (i := 0) (x := 0) (by simp) rfl (by simp),
    contractOf_eq_some (agent := agentOne) (i := 0) (x := 1) (by simp) rfl (by simp)]
  decide

example : Nonempty (ProposalOrder Empty Empty) :=
  ⟨⟨fun _ _ h => Classical.choose h, fun _ _ h => Classical.choose_spec h⟩⟩

example (o : ProposalOrder (Fin 2) (Fin 2)) :
    offerStep agent2 branch2 q1 pref2 prio1 o [0, 1] = [0, 1] := by
  classical
  have h : ¬ (proposers agent2 branch2 q1 pref2 prio1 [0, 1].toFinset).Nonempty := by
    rintro ⟨i, hi⟩
    obtain ⟨m, _, hm⟩ := exists_proposal (mem_proposers.1 hi).2.2
    exact (proposal_not_mem hi hm) ((by decide : ∀ x : Fin 2, x ∈ [0, 1].toFinset) m.val)
  simp only [offerStep, h, ↓reduceDIte]

end MathlibExtTest.GameTheory.Matching.SlotSpecificPriorities
