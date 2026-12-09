/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.Matching.SlotSpecificPriorities.SlotAssignment

/-!
# The cumulative offer process with slot-specific priorities

WORK IN PROGRESS
-/

@[expose] public section

namespace MathlibExt.GameTheory.Matching.SlotSpecificPriorities

open Finset MathlibExt.Order

/- A proposal order: a rule that, given the proposals made so far and the set of agents that may
propose, picks one of these agents. -/
structure ProposalOrder (I X : Type*) where
  /-- The agent picked. -/
  select : List X → Finset I → I
  /-- The agent picked may propose. -/
  select_mem : ∀ h E, E.Nonempty → select h E ∈ E

variable {I B X : Type*} [Fintype X] [DecidableEq X] [DecidableEq I] [DecidableEq B]
  (agent : X → I) (branch : X → B) (q : B → ℕ)
  (pref : ∀ i : I, StrictTotalOrder (Option { x : X // agent x = i }))
  (slotPrio : ∀ (b : B), Fin (q b) → StrictTotalOrder (Option { x : X // branch x = b }))

/- The contracts held when the offers are `A`: each branch holds its choice from its offers. -/
noncomputable def heldContracts (A : Finset X) : Finset X :=
  (A.image branch).biUnion fun b => branchChoice agent branch q slotPrio A b

/- The acceptable contracts of agent `i` that have not been rejected, the offers being `A`: those
not offered, or offered and held. -/
noncomputable def openContracts (A : Finset X) (i : I) : Finset { x : X // agent x = i } := by
  classical
  exact univ.filter fun m => (pref i).lt (some m) none ∧
    (m.val ∉ A ∨ m.val ∈ heldContracts agent branch q slotPrio A)

/- The agents that may propose: those for whom no contract is held and who have an acceptable
contract not yet rejected. -/
noncomputable def proposers (A : Finset X) : Finset I :=
  (univ.image agent).filter fun i =>
    (∀ x ∈ heldContracts agent branch q slotPrio A, agent x ≠ i) ∧
      (openContracts agent branch q pref slotPrio A i).Nonempty

/- The contract agent `i` proposes: its most preferred acceptable contract not yet rejected. -/
noncomputable def proposal (A : Finset X) (i : I) : Option X :=
  if h : (openContracts agent branch q pref slotPrio A i).Nonempty then
    (best (pref i) ((openContracts agent branch q pref slotPrio A i).map
      ⟨some, fun _ _ e => Option.some_inj.1 e⟩) (h.map)).map Subtype.val
  else none

/- One step of the process, on the list of the proposals made so far. -/
noncomputable def offerStep (order : ProposalOrder I X) (h : List X) : List X :=
  if (proposers agent branch q pref slotPrio h.toFinset).Nonempty then
    match proposal agent branch q pref slotPrio h.toFinset
        (order.select h (proposers agent branch q pref slotPrio h.toFinset)) with
    | some x => h ++ [x]
    | none => h
  else h

/- The proposals made in the first `n` steps. -/
noncomputable def offerHistory (order : ProposalOrder I X) (n : ℕ) : List X :=
  (offerStep agent branch q pref slotPrio order)^[n] []

/-- **Cumulative offer process with slot-specific priorities.** WORK IN PROGRESS -/
noncomputable def cumulativeOfferOutcome (order : ProposalOrder I X) : Finset X :=
  heldContracts agent branch q slotPrio
    (offerHistory agent branch q pref slotPrio order (Fintype.card X)).toFinset

/-! ### The process stops within as many steps as there are contracts -/

variable {agent branch q pref slotPrio}

theorem mem_proposers {A : Finset X} {i : I} :
    i ∈ proposers agent branch q pref slotPrio A ↔
      i ∈ univ.image agent ∧ (∀ x ∈ heldContracts agent branch q slotPrio A, agent x ≠ i) ∧
        (openContracts agent branch q pref slotPrio A i).Nonempty := by
  simp only [proposers, mem_filter]

theorem mem_openContracts {A : Finset X} {i : I} {m : { x : X // agent x = i }} :
    m ∈ openContracts agent branch q pref slotPrio A i ↔
      (pref i).lt (some m) none ∧
        (m.val ∉ A ∨ m.val ∈ heldContracts agent branch q slotPrio A) := by
  classical
  simp [openContracts]

-- A proposer proposes one of its open contracts.
theorem exists_proposal {A : Finset X} {i : I}
    (hi : (openContracts agent branch q pref slotPrio A i).Nonempty) :
    ∃ m ∈ openContracts agent branch q pref slotPrio A i,
      proposal agent branch q pref slotPrio A i = some m.val := by
  simp only [proposal, hi, ↓reduceDIte]
  have hmem := best_mem (pref i) ((openContracts agent branch q pref slotPrio A i).map
      ⟨some, fun _ _ e => Option.some_inj.1 e⟩) (hi.map)
  rw [mem_map] at hmem
  obtain ⟨m, hm, he⟩ := hmem
  refine ⟨m, hm, ?_⟩
  rw [← he]
  rfl

-- The contract a proposer proposes has not been offered before.
theorem proposal_not_mem {A : Finset X} {i : I} {x : X}
    (hi : i ∈ proposers agent branch q pref slotPrio A)
    (hx : proposal agent branch q pref slotPrio A i = some x) : x ∉ A := by
  rw [mem_proposers] at hi
  obtain ⟨m, hm, hmx⟩ := exists_proposal hi.2.2
  rw [hx, Option.some_inj] at hmx
  subst hmx
  rw [mem_openContracts] at hm
  rcases hm.2 with h | h
  · exact h
  · exact absurd m.2 (hi.2.1 _ h)

-- Each step either adds a contract not offered before or leaves no proposer.
private theorem offerHistory_spec (order : ProposalOrder I X) (n : ℕ) :
    (offerHistory agent branch q pref slotPrio order n).Nodup ∧
      ((offerHistory agent branch q pref slotPrio order n).length = n ∨
        proposers agent branch q pref slotPrio
          (offerHistory agent branch q pref slotPrio order n).toFinset = ∅) := by
  induction n with
  | zero => exact ⟨List.nodup_nil, Or.inl rfl⟩
  | succ n ih =>
    have hstep : offerHistory agent branch q pref slotPrio order (n + 1) =
        offerStep agent branch q pref slotPrio order
          (offerHistory agent branch q pref slotPrio order n) :=
      Function.iterate_succ_apply' _ _ _
    rw [hstep]
    set h := offerHistory agent branch q pref slotPrio order n
    by_cases hE : (proposers agent branch q pref slotPrio h.toFinset).Nonempty
    · have hsel := order.select_mem h _ hE
      obtain ⟨m, -, hm⟩ := exists_proposal ((mem_proposers.1 hsel).2.2)
      have hnew := proposal_not_mem hsel hm
      have hlen : h.length = n := by
        rcases ih.2 with h' | h'
        · exact h'
        · exact absurd h' (nonempty_iff_ne_empty.1 hE)
      simp only [offerStep, hE, ↓reduceIte, hm]
      refine ⟨List.nodup_append.2 ⟨ih.1, List.nodup_singleton _, ?_⟩, Or.inl (by simp [hlen])⟩
      intro a ha b hb
      rw [List.mem_singleton] at hb
      subst hb
      exact fun e => hnew (List.mem_toFinset.2 (e ▸ ha))
    · simp only [offerStep, hE, ↓reduceIte]
      exact ⟨ih.1, Or.inr (not_nonempty_iff_eq_empty.1 hE)⟩

/- After as many steps as there are contracts, no agent can propose: the process has stopped. -/
theorem proposers_offerHistory_card (order : ProposalOrder I X) :
    proposers agent branch q pref slotPrio
      (offerHistory agent branch q pref slotPrio order (Fintype.card X)).toFinset = ∅ := by
  obtain ⟨hnd, hlen | hE⟩ := offerHistory_spec (agent := agent) (branch := branch) (q := q)
    (pref := pref) (slotPrio := slotPrio) order (Fintype.card X)
  · -- Every contract has been offered.
    have huniv : (offerHistory agent branch q pref slotPrio order (Fintype.card X)).toFinset =
        univ := by
      apply eq_univ_of_card
      rw [List.toFinset_card_of_nodup hnd, hlen]
    rw [eq_empty_iff_forall_notMem]
    intro i hi
    obtain ⟨m, hm, hx⟩ := exists_proposal (mem_proposers.1 hi).2.2
    exact proposal_not_mem hi hx (huniv ▸ mem_univ _)
  · exact hE

/-! ### The mechanism and its incentive properties -/

variable (agent branch q slotPrio)

/- The cumulative offer mechanism for a proposal order: the outcome of the process for each
profile of the agents' preferences. -/
noncomputable def cumulativeOfferMechanism (order : ProposalOrder I X)
    (P : ∀ i : I, StrictTotalOrder (Option { x : X // agent x = i })) : Finset X :=
  cumulativeOfferOutcome agent branch q P slotPrio order

/- The contract of agent `i` in a set of contracts, if it has one. -/
noncomputable def contractOf (Y : Finset X) (i : I) : Option { x : X // agent x = i } := by
  classical
  exact if h : ∃ x ∈ Y, agent x = i then
    some ⟨Classical.choose h, (Classical.choose_spec h).2⟩ else none

/-- **Strategy-proof direct mechanism.** WORK IN PROGRESS -/
def IsStrategyProof
    (φ : (∀ i : I, StrictTotalOrder (Option { x : X // agent x = i })) → Finset X) : Prop :=
  ∀ (P : ∀ i : I, StrictTotalOrder (Option { x : X // agent x = i })) (i : I)
    (Pi : StrictTotalOrder (Option { x : X // agent x = i })), Pi ≠ P i →
      ¬ (P i).lt (contractOf agent (φ (Function.update P i Pi)) i) (contractOf agent (φ P) i)

/-- **Group strategy-proof direct mechanism.** WORK IN PROGRESS -/
def IsGroupStrategyProof
    (φ : (∀ i : I, StrictTotalOrder (Option { x : X // agent x = i })) → Finset X) : Prop :=
  ∀ (P P' : ∀ i : I, StrictTotalOrder (Option { x : X // agent x = i })) (I' : Finset I),
    (∃ i ∈ I', P' i ≠ P i) →
      ¬ ∀ i ∈ I', (P i).lt (contractOf agent (φ fun j => if j ∈ I' then P' j else P j) i)
        (contractOf agent (φ P) i)

end MathlibExt.GameTheory.Matching.SlotSpecificPriorities
