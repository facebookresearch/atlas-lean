/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.Matching.SlotSpecificPriorities.CumulativeOfferSlots
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.FinCases

/-! # Tests for slot assignments in the cumulative offer process

The theorem for any market, proposal order, branch and slot, between any two steps and between
consecutive steps.

`agentU`, `branchU`, `qU`, `prefU`, `prioU`: one agent, one contract, one branch with one slot; the
agent and the slot both rank the contract above the null contract. For every proposal order, the
first step offers the contract, and the slot, assigned the null contract before any offer, is
assigned the contract after the first step: the theorem's improvement is strict there.
-/

namespace MathlibExtTest.GameTheory.Matching.CumulativeOfferSlots

open Finset MathlibExt.Order MathlibExt.GameTheory.Matching.SlotSpecificPriorities

/-! ### The theorem in general -/

example {I B X : Type*} [Fintype X] [DecidableEq X] [DecidableEq I] [DecidableEq B]
    (agent : X → I) (branch : X → B) (q : B → ℕ)
    (pref : ∀ i : I, StrictTotalOrder (Option { x : X // agent x = i }))
    (slotPrio : ∀ (b : B), Fin (q b) → StrictTotalOrder (Option { x : X // branch x = b }))
    (order : ProposalOrder I X) (b : B) (ℓ : Fin (q b)) (k : ℕ) :
    slotAssignment agent branch q slotPrio
        ((offerHistory agent branch q pref slotPrio order (k + 1)).toFinset.filter
          fun x => branch x = b) b ℓ =
        slotAssignment agent branch q slotPrio
          ((offerHistory agent branch q pref slotPrio order k).toFinset.filter
            fun x => branch x = b) b ℓ ∨
      (slotPrio b ℓ).lt
        (slotAssignment agent branch q slotPrio
          ((offerHistory agent branch q pref slotPrio order (k + 1)).toFinset.filter
            fun x => branch x = b) b ℓ)
        (slotAssignment agent branch q slotPrio
          ((offerHistory agent branch q pref slotPrio order k).toFinset.filter
            fun x => branch x = b) b ℓ) :=
  slotAssignment_offerHistory_eq_or_lt_of_le order b ℓ (Nat.le_succ k)

/-! ### One agent, one contract, one slot -/

-- A strict total order from an injective ranking, rank `0` at the top.
def ofRank {α : Type*} (r : α → ℕ) (hr : Function.Injective r) : StrictTotalOrder α where
  lt a b := r a < r b
  irrefl _ := lt_irrefl _
  trans h h' := h.trans h'
  total h := Nat.lt_or_gt_of_ne fun e => h (hr e)

instance {α : Type*} (r : α → ℕ) (hr : Function.Injective r) : DecidableRel (ofRank r hr).lt :=
  fun a b => inferInstanceAs (Decidable (r a < r b))

def agentU : Fin 1 → Fin 1 := fun _ => 0

def branchU : Fin 1 → Fin 1 := fun _ => 0

abbrev qU : Fin 1 → ℕ := fun _ => 1

-- The agent ranks its contract above the null contract.
abbrev prefU (i : Fin 1) : StrictTotalOrder (Option { x : Fin 1 // agentU x = i }) :=
  ofRank (fun o => o.elim 1 fun _ => 0) (by fin_cases i; decide)

-- The slot ranks the contract above the null contract.
abbrev prioU (b : Fin 1) (ℓ : Fin (qU b)) :
    StrictTotalOrder (Option { x : Fin 1 // branchU x = b }) :=
  ofRank (fun o => o.elim 1 fun _ => 0) (by fin_cases b; decide)

-- For every proposal order, the first step offers the contract.
theorem offerHistory_one (o : ProposalOrder (Fin 1) (Fin 1)) :
    offerHistory agentU branchU qU prefU prioU o 1 = [0] := by
  have hE : (proposers agentU branchU qU prefU prioU ([] : List (Fin 1)).toFinset).Nonempty :=
    ⟨0, mem_proposers.2 ⟨by simp [agentU], by simp [heldContracts],
      ⟨⟨0, rfl⟩, mem_openContracts.2 ⟨by decide, Or.inl (by simp)⟩⟩⟩⟩
  have hsel := o.select_mem [] _ hE
  obtain ⟨m, -, hm⟩ := exists_proposal (mem_proposers.1 hsel).2.2
  have hm0 : m.val = 0 := Subsingleton.elim _ _
  show offerStep agentU branchU qU prefU prioU o [] = [0]
  simp only [offerStep, hE, ↓reduceDIte, hm, hm0, List.nil_append]

-- From no contract, the slot is assigned the null contract; from the contract, the contract.
theorem slotAssignment_empty : slotAssignment agentU branchU qU prioU ∅ 0 = fun _ => none := by
  refine (eq_slotAssignment fun ℓ => ?_).symm
  fin_cases ℓ
  simp only [IsSlotChoice, slotCandidates]
  decide

theorem slotAssignment_singleton :
    slotAssignment agentU branchU qU prioU {0} 0 = fun _ => some ⟨0, rfl⟩ := by
  refine (eq_slotAssignment fun ℓ => ?_).symm
  fin_cases ℓ
  simp only [IsSlotChoice, slotCandidates]
  decide

-- Before any offer, the slot is assigned the null contract.
theorem slotAssignment_zero (o : ProposalOrder (Fin 1) (Fin 1)) :
    slotAssignment agentU branchU qU prioU
      ((offerHistory agentU branchU qU prefU prioU o 0).toFinset.filter
        fun x => branchU x = 0) 0 0 = none := by
  have h : ((offerHistory agentU branchU qU prefU prioU o 0).toFinset.filter
      fun x => branchU x = 0) = ∅ := rfl
  rw [h, slotAssignment_empty]

-- After the first step, the slot is assigned the contract.
theorem slotAssignment_one (o : ProposalOrder (Fin 1) (Fin 1)) :
    slotAssignment agentU branchU qU prioU
      ((offerHistory agentU branchU qU prefU prioU o 1).toFinset.filter
        fun x => branchU x = 0) 0 0 = some ⟨0, rfl⟩ := by
  have h : ((offerHistory agentU branchU qU prefU prioU o 1).toFinset.filter
      fun x => branchU x = 0) = {0} := by
    rw [offerHistory_one]
    decide
  rw [h, slotAssignment_singleton]

-- So between steps `0` and `1` the slot's contract improves strictly, as the theorem allows.
example (o : ProposalOrder (Fin 1) (Fin 1)) :
    (prioU 0 0).lt
      (slotAssignment agentU branchU qU prioU
        ((offerHistory agentU branchU qU prefU prioU o 1).toFinset.filter
          fun x => branchU x = 0) 0 0)
      (slotAssignment agentU branchU qU prioU
        ((offerHistory agentU branchU qU prefU prioU o 0).toFinset.filter
          fun x => branchU x = 0) 0 0) := by
  rw [slotAssignment_one, slotAssignment_zero]
  decide

end MathlibExtTest.GameTheory.Matching.CumulativeOfferSlots
