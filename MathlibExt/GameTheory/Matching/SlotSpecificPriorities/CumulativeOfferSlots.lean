/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.Matching.SlotSpecificPriorities.CumulativeOffer

/-!
# Slot assignments improve during the cumulative offer process

In the cumulative offer process with slot-specific priorities, every branch computes its choice
from the contracts offered to it so far, slot by slot. As the offers accumulate, the contract
assigned to each slot improves weakly under the slot's priority.

## Main results

* `slotAssignment_offerHistory_eq_or_lt_of_le`: for steps `n ≤ n'` of the process, every slot of
  every branch ranks the contract it is assigned from the offers of the first `n'` steps weakly
  above the one it is assigned from the offers of the first `n` steps.

## Implementation notes

* The offers made to branch `b` in the first `n` steps are the contracts of branch `b` in
  `offerHistory … n`. A slot's candidates are contracts of its branch, so computing the branch's
  choice from all the offers assigns the same contracts to its slots.
* A step adds a contract of an agent for whom no branch holds a contract. Removing that agent's
  earlier offers to the branch, one at a time, changes no slot, and adding the agent's offers back
  improves every slot weakly: the two parts of `slotAssignment_erase_and_union`.

## References

* S. D. Kominers and T. Sönmez, *Matching with slot-specific priorities: Theory*, Theoretical
  Economics 11 (2016), 683–710, Appendix, Lemmas A.2 and A.3 in the proof of Theorem A.1.
-/

@[expose] public section

namespace MathlibExt.GameTheory.Matching.SlotSpecificPriorities

open Finset MathlibExt.Order

variable {I B X : Type*} [DecidableEq X] [DecidableEq I] [DecidableEq B]
  {agent : X → I} {branch : X → B} {q : B → ℕ}
  {slotPrio : ∀ (b : B), Fin (q b) → StrictTotalOrder (Option { x : X // branch x = b })}

-- Two sets with the same contracts at branch `b` give the slots of `b` the same contracts.
private theorem slotAssignment_congr {Y Y' : Finset X} {b : B}
    (h : ∀ x, branch x = b → (x ∈ Y ↔ x ∈ Y')) :
    slotAssignment agent branch q slotPrio Y b = slotAssignment agent branch q slotPrio Y' b := by
  have hc : ∀ (t : Fin (q b) → Option { x : X // branch x = b }) (ℓ : Fin (q b)),
      slotCandidates agent branch q Y b t ℓ = slotCandidates agent branch q Y' b t ℓ := by
    intro t ℓ
    ext m
    cases m with
    | none =>
      simp only [none_mem_slotCandidates]
    | some m =>
      rw [mem_slotCandidates_some, mem_slotCandidates_some, h m.val m.2]
  symm
  apply eq_slotAssignment
  intro ℓ
  have h' := isSlotChoice_slotAssignment (agent := agent) (slotPrio := slotPrio) Y' b ℓ
  rw [IsSlotChoice, ← hc] at h'
  exact h'

-- A contract of the branch's choice is one of the given contracts at that branch.
private theorem mem_of_mem_branchChoice {Y : Finset X} {b : B} {x : X}
    (hx : x ∈ branchChoice agent branch q slotPrio Y b) : x ∈ Y ∧ branch x = b := by
  obtain ⟨ℓ, hℓ⟩ := mem_branchChoice.1 hx
  have hmem := (isSlotChoice_slotAssignment (agent := agent) (slotPrio := slotPrio) Y b ℓ).1
  cases ht : slotAssignment agent branch q slotPrio Y b ℓ with
  | none =>
    rw [ht] at hℓ
    exact absurd hℓ (by simp)
  | some m =>
    rw [ht] at hℓ hmem
    simp only [Option.map_some, Option.some_inj] at hℓ
    subst hℓ
    rw [mem_slotCandidates_some] at hmem
    exact ⟨hmem.1, m.2⟩

-- Removing contracts that no slot is assigned, one at a time, changes no slot.
private theorem slotAssignment_sdiff {Z R : Finset X} {b : B}
    (hR : ∀ r ∈ R, r ∉ branchChoice agent branch q slotPrio Z b) :
    slotAssignment agent branch q slotPrio (Z \ R) b =
      slotAssignment agent branch q slotPrio Z b := by
  induction R using Finset.induction_on with
  | empty => rw [sdiff_empty]
  | insert r R _ ih =>
    have ih' := ih fun r' hr' => hR r' (mem_insert_of_mem hr')
    have hbc : branchChoice agent branch q slotPrio (Z \ R) b =
        branchChoice agent branch q slotPrio Z b := by
      unfold branchChoice
      rw [ih']
    rw [sdiff_insert]
    by_cases hrZ : r ∈ Z \ R
    · funext ℓ
      rw [(slotAssignment_erase_and_union b).1 (Z \ R) r hrZ
        (hbc ▸ hR r (mem_insert_self r R)) ℓ, ih']
    · rw [erase_eq_of_notMem hrZ, ih']

variable [Fintype X] {pref : ∀ i : I, StrictTotalOrder (Option { x : X // agent x = i })}

-- One proposal improves every slot of every branch weakly.
private theorem slotAssignment_insert_proposal {A : Finset X} {i : I} {x : X}
    (hi : i ∈ proposers agent branch q pref slotPrio A)
    (hx : proposal agent branch q pref slotPrio A i = some x) (b : B) (ℓ : Fin (q b)) :
    slotAssignment agent branch q slotPrio ((insert x A).filter fun y => branch y = b) b ℓ =
        slotAssignment agent branch q slotPrio (A.filter fun y => branch y = b) b ℓ ∨
      (slotPrio b ℓ).lt
        (slotAssignment agent branch q slotPrio ((insert x A).filter fun y => branch y = b) b ℓ)
        (slotAssignment agent branch q slotPrio (A.filter fun y => branch y = b) b ℓ) := by
  -- The proposed contract is a contract of the proposer.
  have hxi : agent x = i := by
    obtain ⟨m, -, hm⟩ := exists_proposal (mem_proposers.1 hi).2.2
    rw [hx, Option.some_inj] at hm
    exact hm ▸ m.2
  by_cases hxb : branch x = b
  swap
  · left
    simp only [filter_insert, hxb, ↓reduceIte]
  obtain ⟨Ab, hAb⟩ : ∃ Ab : Finset X, Ab = A.filter fun y => branch y = b := ⟨_, rfl⟩
  obtain ⟨R, hRdef⟩ : ∃ R : Finset X, R = Ab.filter fun y => agent y = i := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : Finset X,
      W = (insert x A).filter fun y => branch y = b ∧ agent y = i := ⟨_, rfl⟩
  have memAb : ∀ y, y ∈ Ab ↔ y ∈ A ∧ branch y = b := fun y => by rw [hAb, mem_filter]
  have memR : ∀ y, y ∈ R ↔ y ∈ Ab ∧ agent y = i := fun y => by rw [hRdef, mem_filter]
  have memW : ∀ y, y ∈ W ↔ y ∈ insert x A ∧ branch y = b ∧ agent y = i := fun y => by
    rw [hW, mem_filter]
  rw [← hAb]
  -- No slot of `b` is assigned a contract of the proposer, for whom no branch holds a contract.
  have hR : ∀ r ∈ R, r ∉ branchChoice agent branch q slotPrio Ab b := by
    intro r hr hrc
    have hAbA : slotAssignment agent branch q slotPrio Ab b =
        slotAssignment agent branch q slotPrio A b :=
      slotAssignment_congr fun y hy => by rw [memAb, and_iff_left hy]
    have hrc' : r ∈ branchChoice agent branch q slotPrio A b := by
      unfold branchChoice at hrc ⊢
      rwa [hAbA] at hrc
    have hrA := mem_of_mem_branchChoice hrc'
    have hheld : r ∈ heldContracts agent branch q slotPrio A := by
      unfold heldContracts
      exact mem_biUnion.2 ⟨b, mem_image.2 ⟨r, hrA.1, hrA.2⟩, hrc'⟩
    exact (mem_proposers.1 hi).2.1 r hheld ((memR r).1 hr).2
  have hdel := slotAssignment_sdiff (agent := agent) (slotPrio := slotPrio) hR
  have hadd := (slotAssignment_erase_and_union (agent := agent) (slotPrio := slotPrio) b).2 i
    (Ab \ R) W
    (fun y hy => by
      obtain ⟨hyAb, hyR⟩ := mem_sdiff.1 hy
      exact ⟨((memAb y).1 hyAb).2, fun e => hyR ((memR y).2 ⟨hyAb, e⟩)⟩)
    (fun w hw => ((memW w).1 hw).2) ℓ
  have hunion : slotAssignment agent branch q slotPrio (Ab \ R ∪ W) b =
      slotAssignment agent branch q slotPrio ((insert x A).filter fun y => branch y = b) b := by
    refine slotAssignment_congr fun y hy => ?_
    rw [mem_union, mem_sdiff, memW, memR, memAb, mem_filter, mem_insert]
    constructor
    · rintro (⟨⟨hyA, -⟩, -⟩ | ⟨hyA, -⟩)
      · exact ⟨Or.inr hyA, hy⟩
      · exact ⟨hyA, hy⟩
    · rintro ⟨hyA, -⟩
      by_cases hyi : agent y = i
      · exact Or.inr ⟨hyA, hy, hyi⟩
      · rcases hyA with rfl | hyA
        · exact absurd hxi hyi
        · exact Or.inl ⟨⟨hyA, hy⟩, fun h => hyi h.2⟩
  rw [hunion, hdel] at hadd
  exact hadd

/-- **Slot assignments improve during the cumulative offer process.** In matching with
slot-specific priorities, each branch $b$ has slots $s^1_b, \dots, s^{q_b}_b$ in order of
precedence, and each slot $s$ has a priority $\Pi^s$, a strict ranking of the contracts at $b$
and the null contract. The choice $C_b(Z)$ of $b$ from a set $Z$ of contracts is computed slot by
slot: slot $s^\ell_b$, in the order $\ell = 1, \dots, q_b$, is assigned the $\Pi^{s^\ell_b}$-maximal
element of the null contract together with the contracts of $Z$ at $b$ whose agents differ from
those of the real contracts assigned to $s^1_b, \dots, s^{\ell - 1}_b$, and $C_b(Z)$ is the set of
the real contracts assigned. Run the cumulative offer process for a proposal order, a rule that
selects at each step one of the agents for whom no branch holds a contract and who have an
acceptable contract that has not been rejected: the selected agent proposes its most preferred
such contract, and each branch holds its choice from all the contracts offered to it. Let
$A^{k+1}_b$ be the set of the contracts offered to $b$ in the first $k$ steps. Then for all
$k \le k'$ and every slot $s$ of $b$, the contract assigned to $s$ in the computation of
$C_b(A^{k'+1}_b)$ and the one assigned to $s$ in the computation of $C_b(A^{k+1}_b)$ are equal,
or $\Pi^s$ ranks the first strictly above the second.

Here a step at which no agent can be selected leaves the offers unchanged, so $A^{k+1}_b$ is
defined for every $k \ge 0$, with $A^1_b = \emptyset$.

Source's version: Kominers and Sönmez state the improvement for steps $\ell < \ell'$ and derive it
from their Lemma A.2, which compares two nested sets of contracts at $b$ in each of which every
agent has at most one contract. The proof here, which removes the proposer's earlier offers to
$b$, none of them assigned to a slot, and then adds its offers back, is derived here.

Source: S. D. Kominers and T. Sönmez, *Matching with slot-specific priorities: Theory*,
Theoretical Economics 11 (2016), 683–710, Appendix, Lemma A.3 and Lemma A.2 in the proof of
Theorem A.1 (pp. 703–704), which are stated there for a proposal order given by one ordering of
the agents for each step. -/
theorem slotAssignment_offerHistory_eq_or_lt_of_le (order : ProposalOrder I X) (b : B)
    (ℓ : Fin (q b)) {n n' : ℕ} (hn : n ≤ n') :
    slotAssignment agent branch q slotPrio
        ((offerHistory agent branch q pref slotPrio order n').toFinset.filter
          fun x => branch x = b) b ℓ =
        slotAssignment agent branch q slotPrio
          ((offerHistory agent branch q pref slotPrio order n).toFinset.filter
            fun x => branch x = b) b ℓ ∨
      (slotPrio b ℓ).lt
        (slotAssignment agent branch q slotPrio
          ((offerHistory agent branch q pref slotPrio order n').toFinset.filter
            fun x => branch x = b) b ℓ)
        (slotAssignment agent branch q slotPrio
          ((offerHistory agent branch q pref slotPrio order n).toFinset.filter
            fun x => branch x = b) b ℓ) := by
  -- One step.
  have hstep : ∀ k, slotAssignment agent branch q slotPrio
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
            fun x => branch x = b) b ℓ) := by
    intro k
    have hk : offerHistory agent branch q pref slotPrio order (k + 1) =
        offerStep agent branch q pref slotPrio order
          (offerHistory agent branch q pref slotPrio order k) :=
      Function.iterate_succ_apply' _ _ _
    rw [hk]
    set h := offerHistory agent branch q pref slotPrio order k
    by_cases hE : (proposers agent branch q pref slotPrio h.toFinset).Nonempty
    · have hsel := order.select_mem h _ hE
      cases hx : proposal agent branch q pref slotPrio h.toFinset
          (order.select h (proposers agent branch q pref slotPrio h.toFinset) hE) with
      | none =>
        left
        simp only [offerStep, hE, ↓reduceDIte, hx]
      | some x =>
        have happ : (offerStep agent branch q pref slotPrio order h).toFinset =
            insert x h.toFinset := by
          simp only [offerStep, hE, ↓reduceDIte, hx, List.toFinset_append, List.toFinset_cons,
            List.toFinset_nil, insert_empty]
          rw [union_comm, ← insert_eq]
        rw [happ]
        exact slotAssignment_insert_proposal hsel hx b ℓ
    · left
      simp only [offerStep, hE, ↓reduceDIte]
  -- Every later step, by induction.
  induction n', hn using Nat.le_induction with
  | base => exact Or.inl rfl
  | succ k _ ih =>
    rcases hstep k with h1 | h1 <;> rcases ih with h2 | h2
    · exact Or.inl (h1.trans h2)
    · exact Or.inr (h1 ▸ h2)
    · exact Or.inr (h2 ▸ h1)
    · exact Or.inr ((slotPrio b ℓ).trans h1 h2)

end MathlibExt.GameTheory.Matching.SlotSpecificPriorities
