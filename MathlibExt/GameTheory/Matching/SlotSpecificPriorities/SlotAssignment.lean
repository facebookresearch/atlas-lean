/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.Matching.SlotSpecificPriorities.Basic
public import Mathlib.Data.Finset.Option

/-!
# Slot assignments of a branch with slot-specific priorities

WORK IN PROGRESS
-/

@[expose] public section

namespace MathlibExt.GameTheory.Matching.SlotSpecificPriorities

open Finset MathlibExt.Order

section Best

variable {α : Type*}

-- A nonempty finite set has an element that a strict total order ranks above all the others.
theorem exists_best (o : StrictTotalOrder α) (s : Finset α) (h : s.Nonempty) :
    ∃ m ∈ s, ∀ m' ∈ s, m ≠ m' → o.lt m m' := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd h (by simp)
  | insert a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · refine ⟨a, mem_insert_self a ∅, fun m' hm' hne => ?_⟩
      simp only [insert_empty, mem_singleton] at hm'
      exact absurd hm'.symm hne
    · obtain ⟨m, hm, hbest⟩ := ih hs
      by_cases hma : o.lt m a
      · refine ⟨m, mem_insert_of_mem hm, fun m' hm' hne => ?_⟩
        rcases mem_insert.1 hm' with rfl | hm'
        · exact hma
        · exact hbest m' hm' hne
      · have hne : a ≠ m := fun e => ha (e ▸ hm)
        have ham : o.lt a m := (o.total hne).resolve_right hma
        refine ⟨a, mem_insert_self a s, fun m' hm' hne' => ?_⟩
        rcases mem_insert.1 hm' with rfl | hm'
        · exact absurd rfl hne'
        · by_cases hmm : m = m'
          · exact hmm ▸ ham
          · exact o.trans ham (hbest m' hm' hmm)

-- The element of a nonempty finite set that a strict total order ranks highest.
noncomputable def best (o : StrictTotalOrder α) (s : Finset α) (h : s.Nonempty) : α :=
  Classical.choose (exists_best o s h)

theorem best_mem (o : StrictTotalOrder α) (s : Finset α) (h : s.Nonempty) : best o s h ∈ s :=
  (Classical.choose_spec (exists_best o s h)).1

theorem best_lt (o : StrictTotalOrder α) (s : Finset α) (h : s.Nonempty) :
    ∀ m' ∈ s, best o s h ≠ m' → o.lt (best o s h) m' :=
  (Classical.choose_spec (exists_best o s h)).2

-- The highest element is unique.
theorem eq_best (o : StrictTotalOrder α) {s : Finset α} (h : s.Nonempty) {m : α} (hm : m ∈ s)
    (hbest : ∀ m' ∈ s, m ≠ m' → o.lt m m') : m = best o s h := by
  by_contra hne
  exact o.irrefl m (o.trans (hbest _ (best_mem o s h) hne) (best_lt o s h m hm (Ne.symm hne)))

-- An element ranked highest in a set is ranked highest in every subset containing it.
theorem best_eq_of_subset (o : StrictTotalOrder α) {s t : Finset α} (hs : s.Nonempty)
    (ht : t.Nonempty) (hst : s ⊆ t) (hm : best o t ht ∈ s) : best o s hs = best o t ht :=
  (eq_best o hs hm fun m' hm' hne => best_lt o t ht m' (hst hm') hne).symm

-- The highest element of a larger set is ranked weakly above the highest element of a smaller
-- one.
theorem best_weakly_above_of_subset (o : StrictTotalOrder α) {s t : Finset α}
    (hs : s.Nonempty) (ht : t.Nonempty) (hst : s ⊆ t) :
    best o t ht = best o s hs ∨ o.lt (best o t ht) (best o s hs) := by
  by_cases he : best o t ht = best o s hs
  · exact Or.inl he
  · exact Or.inr (best_lt o t ht _ (hst (best_mem o s hs)) he)

end Best

variable {I B X : Type*} [DecidableEq X] [DecidableEq I] [DecidableEq B]
  (agent : X → I) (branch : X → B) (q : B → ℕ)
  (slotPrio : ∀ (b : B), Fin (q b) → StrictTotalOrder (Option { x : X // branch x = b }))

theorem none_mem_slotCandidates (Y : Finset X) (b : B)
    (taken : Fin (q b) → Option { x : X // branch x = b }) (ℓ : Fin (q b)) :
    none ∈ slotCandidates agent branch q Y b taken ℓ := by
  simp [slotCandidates]

theorem slotCandidates_nonempty (Y : Finset X) (b : B)
    (taken : Fin (q b) → Option { x : X // branch x = b }) (ℓ : Fin (q b)) :
    (slotCandidates agent branch q Y b taken ℓ).Nonempty :=
  ⟨none, none_mem_slotCandidates agent branch q Y b taken ℓ⟩

theorem mem_slotCandidates_some {Y : Finset X} {b : B}
    {taken : Fin (q b) → Option { x : X // branch x = b }} {ℓ : Fin (q b)}
    {m : { x : X // branch x = b }} :
    some m ∈ slotCandidates agent branch q Y b taken ℓ ↔
      m.val ∈ Y ∧ ∀ ℓ' : Fin (q b), ℓ'.val < ℓ.val →
        Option.map (fun m : { x : X // branch x = b } => agent m.val) (taken ℓ') ≠
          some (agent m.val) := by
  unfold slotCandidates
  rw [mem_union, mem_singleton]
  simp only [reduceCtorEq, or_false, mem_map, mem_filter, mem_subtype]
  constructor
  · rintro ⟨a, ⟨ha, hall⟩, he⟩
    obtain rfl : a = m := Option.some_inj.1 he
    exact ⟨ha, hall⟩
  · rintro ⟨ha, hall⟩
    exact ⟨m, ⟨ha, hall⟩, rfl⟩

-- The candidates of a slot only depend on the contracts taken by the earlier slots.
theorem slotCandidates_congr {Y : Finset X} {b : B}
    {taken taken' : Fin (q b) → Option { x : X // branch x = b }} {ℓ : Fin (q b)}
    (h : ∀ ℓ' : Fin (q b), ℓ'.val < ℓ.val → taken ℓ' = taken' ℓ') :
    slotCandidates agent branch q Y b taken ℓ = slotCandidates agent branch q Y b taken' ℓ := by
  unfold slotCandidates
  congr 2
  apply Finset.filter_congr
  intro a _
  exact forall_congr' fun ℓ' => imp_congr_right fun hℓ' => by rw [h ℓ' hℓ']

/-! ### The slot assignment -/

-- The contracts taken by the first `n` slots, the later slots taking the null contract.
noncomputable def takenUpTo (Y : Finset X) (b : B) :
    ℕ → Fin (q b) → Option { x : X // branch x = b }
  | 0 => fun _ => none
  | n + 1 => fun ℓ => if ℓ.val = n then
      best (slotPrio b ℓ) (slotCandidates agent branch q Y b (takenUpTo Y b n) ℓ)
        (slotCandidates_nonempty agent branch q Y b _ ℓ)
    else takenUpTo Y b n ℓ

/- The contract, possibly null, assigned to each slot of branch `b` in the computation of the
branch's choice from `Y`. -/
noncomputable def slotAssignment (Y : Finset X) (b : B) :
    Fin (q b) → Option { x : X // branch x = b } :=
  takenUpTo agent branch q slotPrio Y b (q b)

/- The branch's choice `C_b(Y)`: the real contracts assigned to its slots. -/
noncomputable def branchChoice (Y : Finset X) (b : B) : Finset X :=
  (univ : Finset (Fin (q b))).biUnion fun ℓ =>
    ((slotAssignment agent branch q slotPrio Y b ℓ).map Subtype.val).toFinset

theorem best_congr {α : Type*} (o : StrictTotalOrder α) {s t : Finset α} (hs : s.Nonempty)
    (ht : t.Nonempty) (h : s = t) : best o s hs = best o t ht := by
  subst h
  rfl

variable {agent branch q slotPrio}

theorem takenUpTo_of_le {Y : Finset X} {b : B} {n : ℕ} {ℓ : Fin (q b)} (h : n ≤ ℓ.val) :
    takenUpTo agent branch q slotPrio Y b n ℓ = none := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [takenUpTo, show ℓ.val ≠ n by omega, ↓reduceIte]
    exact ih (by omega)

theorem takenUpTo_of_lt {Y : Finset X} {b : B} {n : ℕ} {ℓ : Fin (q b)} (h : ℓ.val < n) :
    takenUpTo agent branch q slotPrio Y b n ℓ =
      takenUpTo agent branch q slotPrio Y b (ℓ.val + 1) ℓ := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hℓ : ℓ.val = n
    · subst hℓ
      rfl
    · conv_lhs => simp only [takenUpTo, hℓ, ↓reduceIte]
      exact ih (by omega)

/- Each slot takes the contract it ranks highest among its candidates given the earlier slots. -/
theorem slotAssignment_eq (Y : Finset X) (b : B) (ℓ : Fin (q b)) :
    slotAssignment agent branch q slotPrio Y b ℓ =
      best (slotPrio b ℓ)
        (slotCandidates agent branch q Y b (slotAssignment agent branch q slotPrio Y b) ℓ)
        (slotCandidates_nonempty agent branch q Y b _ ℓ) := by
  have h1 : slotAssignment agent branch q slotPrio Y b ℓ =
      takenUpTo agent branch q slotPrio Y b (ℓ.val + 1) ℓ := takenUpTo_of_lt ℓ.isLt
  rw [h1]
  simp only [takenUpTo, ↓reduceIte]
  refine best_congr _ _ _ (slotCandidates_congr agent branch q fun ℓ' hℓ' => ?_)
  rw [takenUpTo_of_lt hℓ']
  exact (takenUpTo_of_lt ℓ'.isLt).symm

theorem isSlotChoice_slotAssignment (Y : Finset X) (b : B) (ℓ : Fin (q b)) :
    IsSlotChoice agent branch q slotPrio Y b (slotAssignment agent branch q slotPrio Y b) ℓ
      (slotAssignment agent branch q slotPrio Y b ℓ) := by
  rw [IsSlotChoice, slotAssignment_eq]
  exact ⟨best_mem _ _ _, best_lt _ _ _⟩

/- The slot assignment is the only assignment in which every slot takes its highest candidate. -/
theorem eq_slotAssignment {Y : Finset X} {b : B}
    {taken : Fin (q b) → Option { x : X // branch x = b }}
    (h : ∀ ℓ, IsSlotChoice agent branch q slotPrio Y b taken ℓ (taken ℓ)) :
    taken = slotAssignment agent branch q slotPrio Y b := by
  funext ℓ
  obtain ⟨n, hn⟩ : ∃ n, ℓ.val = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing ℓ with
  | _ n ih =>
    rw [slotAssignment_eq]
    have hc : slotCandidates agent branch q Y b taken ℓ =
        slotCandidates agent branch q Y b (slotAssignment agent branch q slotPrio Y b) ℓ :=
      slotCandidates_congr agent branch q fun ℓ' hℓ' => ih ℓ'.val (hn ▸ hℓ') ℓ' rfl
    obtain ⟨hmem, hbest⟩ := h ℓ
    rw [hc] at hmem hbest
    exact eq_best _ _ hmem hbest

theorem mem_branchChoice {Y : Finset X} {b : B} {x : X} :
    x ∈ branchChoice agent branch q slotPrio Y b ↔
      ∃ ℓ : Fin (q b), Option.map Subtype.val (slotAssignment agent branch q slotPrio Y b ℓ) =
        some x := by
  simp [branchChoice, Option.mem_toFinset]

/- The branch's choice is the set of real contracts of the slot assignment. -/
theorem isBranchChoice_iff {Y : Finset X} {b : B} {C : Finset X} :
    IsBranchChoice agent branch q slotPrio Y b C ↔
      C = branchChoice agent branch q slotPrio Y b := by
  constructor
  · rintro ⟨taken, htaken, hC⟩
    obtain rfl := eq_slotAssignment htaken
    ext x
    rw [hC, mem_branchChoice]
  · rintro rfl
    exact ⟨_, isSlotChoice_slotAssignment Y b, fun x => mem_branchChoice⟩

end MathlibExt.GameTheory.Matching.SlotSpecificPriorities
