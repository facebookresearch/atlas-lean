/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.Matching.SlotSpecificPriorities.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The agent–slot market of a market with slot-specific priorities

Kominers and Sönmez associate with a market with slot-specific priorities a one-to-one market
between agents and slots: a slot-contract pairs a contract with a slot of its branch, each slot
ranks the slot-contracts at it by its priority, and each agent ranks the slot-contracts of its
contracts by its preference, breaking ties by the precedence of the slots. A slot-outcome is
slot-stable when every agent and every slot holds at most one acceptable slot-contract and no
slot-contract blocks it (`IsSlotStable`); the contracts of a slot-stable slot-outcome form an
outcome (`isOutcome_projection`).

## Main definitions

* `IsSlotStable`: slot-stability of a slot-outcome.
* `IsAgentOptimalSlotStable`: a slot-stable slot-outcome that every agent weakly prefers to every
  slot-stable slot-outcome.

## Main results

* `isOutcome_projection`: the projection of a slot-stable slot-outcome is an outcome.

## Implementation notes

A slot-contract is a contract `x` together with a slot `ℓ : Fin (q (branch x))` of its branch, and
a slot is a branch `b` with an index `ℓ : Fin (q b)`, in precedence order. The orders of the agents
and the slots are relations on `Option` of the slot-contracts, `none` being the null contract. The
slot-contract that an agent or a slot holds in a slot-outcome is the one with its agent or at that
slot, if there is one, and the null contract otherwise.

## References

* S. D. Kominers and T. Sönmez, *Matching with slot-specific priorities: Theory*, Theoretical
  Economics 11 (2016), 683–710, Section 3.1 and Definition 5.
-/

@[expose] public section

namespace MathlibExt.GameTheory.Matching.SlotSpecificPriorities

open Finset MathlibExt.Order

variable {I B X : Type*} [DecidableEq X] [DecidableEq I] [DecidableEq B]
  (agent : X → I) (branch : X → B) (q : B → ℕ)
  (pref : ∀ i : I, StrictTotalOrder (Option { x : X // agent x = i }))
  (slotPrio : ∀ (b : B), Fin (q b) → StrictTotalOrder (Option { x : X // branch x = b }))

/- A slot-contract `⟨x; s⟩`: a contract `x` and a slot of its branch. -/
abbrev SlotContract := Σ x : X, Fin (q (branch x))

variable {branch q} in
/- The slot-contract `t` is at the slot with index `ℓ` of branch `b`. -/
def AtSlot (t : SlotContract branch q) (b : B) (ℓ : Fin (q b)) : Prop :=
  branch t.1 = b ∧ t.2.val = ℓ.val

instance {t : SlotContract branch q} {b : B} {ℓ : Fin (q b)} : Decidable (AtSlot t b ℓ) :=
  inferInstanceAs (Decidable (_ ∧ _))

/- The order `Π̃^s` of the slot with index `ℓ` of branch `b`: a slot-contract at the slot is ranked
by the slot's priority, and the null contract is ranked above every slot-contract of another
slot. -/
def SlotRanks (b : B) (ℓ : Fin (q b)) :
    Option (SlotContract branch q) → Option (SlotContract branch q) → Prop
  | some t, some t' => ∃ (h : branch t.1 = b) (h' : branch t'.1 = b),
      t.2.val = ℓ.val ∧ t'.2.val = ℓ.val ∧ (slotPrio b ℓ).lt (some ⟨t.1, h⟩) (some ⟨t'.1, h'⟩)
  | none, some t => ¬ AtSlot t b ℓ ∨
      ∃ h : branch t.1 = b, t.2.val = ℓ.val ∧ (slotPrio b ℓ).lt none (some ⟨t.1, h⟩)
  | some t, none => ∃ h : branch t.1 = b, t.2.val = ℓ.val ∧ (slotPrio b ℓ).lt (some ⟨t.1, h⟩) none
  | none, none => False

/- The order `P̃_i` of agent `i`: its slot-contracts are ranked by its preference over their
contracts, ties broken by the precedence of the slots, and the null contract is ranked above every
slot-contract of another agent. -/
def AgentRanks (i : I) :
    Option (SlotContract branch q) → Option (SlotContract branch q) → Prop
  | some t, some t' => ∃ (h : agent t.1 = i) (h' : agent t'.1 = i),
      (pref i).lt (some ⟨t.1, h⟩) (some ⟨t'.1, h'⟩) ∨ (t.1 = t'.1 ∧ t.2.val < t'.2.val)
  | none, some t => agent t.1 ≠ i ∨ ∃ h : agent t.1 = i, (pref i).lt none (some ⟨t.1, h⟩)
  | some t, none => ∃ h : agent t.1 = i, (pref i).lt (some ⟨t.1, h⟩) none
  | none, none => False

/- The projection `ϖ(Ỹ)` of a slot-outcome: the contracts that occur in it. -/
def projection (Yt : Finset (SlotContract branch q)) : Finset X :=
  Yt.image Sigma.fst

/- The slot-contract that agent `i` holds in a slot-outcome: one with agent `i`, if there is one,
and the null contract otherwise. -/
noncomputable def agentHolding (Yt : Finset (SlotContract branch q)) (i : I) :
    Option (SlotContract branch q) := by
  classical
  exact if h : ∃ t ∈ Yt, agent t.1 = i then some (Classical.choose h) else none

variable {branch q} in
/- The slot-contract that a slot holds in a slot-outcome: one at the slot, if there is one, and
the null contract otherwise. -/
noncomputable def slotHolding (Yt : Finset (SlotContract branch q)) (b : B) (ℓ : Fin (q b)) :
    Option (SlotContract branch q) := by
  classical
  exact if h : ∃ t ∈ Yt, AtSlot t b ℓ then some (Classical.choose h) else none

/-- **The agent–slot market and slot-stability.** WORK IN PROGRESS -/
def IsSlotStable (Yt : Finset (SlotContract branch q)) : Prop :=
  (∀ i : I, (Yt.filter fun t => agent t.1 = i).card ≤ 1 ∧
      ∀ t ∈ Yt, agent t.1 = i → AgentRanks agent branch q pref i (some t) none) ∧
    (∀ (b : B) (ℓ : Fin (q b)), (Yt.filter fun t => AtSlot t b ℓ).card ≤ 1 ∧
      ∀ t ∈ Yt, AtSlot t b ℓ → SlotRanks branch q slotPrio b ℓ (some t) none) ∧
    ¬ ∃ t ∉ Yt, AgentRanks agent branch q pref (agent t.1) (some t)
        (agentHolding agent branch q Yt (agent t.1)) ∧
      SlotRanks branch q slotPrio (branch t.1) t.2 (some t) (slotHolding Yt (branch t.1) t.2)

/-- **Agent-optimal slot-stable slot-outcome.** WORK IN PROGRESS -/
def IsAgentOptimalSlotStable (Yt : Finset (SlotContract branch q)) : Prop :=
  IsSlotStable agent branch q pref slotPrio Yt ∧
    ∀ Zt, IsSlotStable agent branch q pref slotPrio Zt → ∀ i : I,
      agentHolding agent branch q Yt i = agentHolding agent branch q Zt i ∨
        AgentRanks agent branch q pref i (agentHolding agent branch q Yt i)
          (agentHolding agent branch q Zt i)

/-- **The projection of a slot-stable slot-outcome is an outcome.** WORK IN PROGRESS -/
theorem isOutcome_projection {Yt : Finset (SlotContract branch q)}
    (h : IsSlotStable agent branch q pref slotPrio Yt) :
    IsOutcome agent branch q (projection branch q Yt) := by
  obtain ⟨hagents, hslots, -⟩ := h
  refine ⟨fun i => ?_, fun b => ?_⟩
  · rw [projection, filter_image]
    exact card_image_le.trans (hagents i).1
  · rw [projection, filter_image]
    refine card_image_le.trans ?_
    have hsub : (Yt.filter fun t => branch t.1 = b) ⊆
        (univ : Finset (Fin (q b))).biUnion fun ℓ => Yt.filter fun t => AtSlot t b ℓ := by
      intro t ht
      rw [mem_filter] at ht
      rw [mem_biUnion]
      refine ⟨⟨t.2.val, ht.2 ▸ t.2.isLt⟩, mem_univ _, mem_filter.2 ⟨ht.1, ht.2, rfl⟩⟩
    calc (Yt.filter fun t => branch t.1 = b).card
        ≤ ((univ : Finset (Fin (q b))).biUnion fun ℓ => Yt.filter fun t => AtSlot t b ℓ).card :=
          card_le_card hsub
      _ ≤ ∑ ℓ : Fin (q b), (Yt.filter fun t => AtSlot t b ℓ).card := card_biUnion_le
      _ ≤ ∑ _ℓ : Fin (q b), 1 := sum_le_sum fun ℓ _ => (hslots b ℓ).1
      _ = q b := by simp

end MathlibExt.GameTheory.Matching.SlotSpecificPriorities
