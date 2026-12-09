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

A branch fills its slots in order of precedence, each slot taking the contract it ranks highest
among the null contract and the offered contracts whose agents the earlier slots have not taken.
This module computes these slot assignments (`slotAssignment`) and the branch's choice
(`branchChoice`), shows that they are the only ones of the framework's slot-by-slot description
(`isBranchChoice_iff`), and compares the slot assignments of related offer sets: removing a
rejected contract changes no slot, and adding the contracts of an agent new to the offer set
leaves every slot weakly better off (`slotAssignment_erase_and_union`).

## Main results

* `slotAssignment_erase_and_union`: Kominers and Sönmez's slot-wise comparisons.

## Implementation notes

The slot assignment is defined slot by slot (`takenUpTo`), choosing in each slot the element that
its priority, a strict total order, ranks above every other candidate (`best`).

## References

* S. D. Kominers and T. Sönmez, *Matching with slot-specific priorities: Theory*, Theoretical
  Economics 11 (2016), 683–710, Section 2 and Appendix (proofs of Lemmas A.1 and 1).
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

/-! ### Comparisons of slot assignments -/

variable (agent branch q) in
theorem slotCandidates_mono {Y Y' : Finset X} (hY : Y ⊆ Y') {b : B}
    (taken : Fin (q b) → Option { x : X // branch x = b }) (ℓ : Fin (q b)) :
    slotCandidates agent branch q Y b taken ℓ ⊆ slotCandidates agent branch q Y' b taken ℓ := by
  intro m hm
  cases m with
  | none => exact none_mem_slotCandidates agent branch q Y' b taken ℓ
  | some m =>
    rw [mem_slotCandidates_some] at hm ⊢
    exact ⟨hY hm.1, hm.2⟩

-- Removing a rejected contract changes no slot's contract (Kominers–Sönmez, Claim 1).
private theorem slotAssignment_erase {Z : Finset X} {b : B} {z : X}
    (hz : z ∉ branchChoice agent branch q slotPrio Z b) :
    slotAssignment agent branch q slotPrio (Z.erase z) b =
      slotAssignment agent branch q slotPrio Z b := by
  symm
  apply eq_slotAssignment
  intro ℓ
  obtain ⟨hmem, hbest⟩ := isSlotChoice_slotAssignment (agent := agent) (slotPrio := slotPrio) Z b ℓ
  refine ⟨?_, fun m' hm' hne => hbest m' (slotCandidates_mono agent branch q
    (erase_subset z Z) _ ℓ hm') hne⟩
  cases ht : slotAssignment agent branch q slotPrio Z b ℓ with
  | none => exact none_mem_slotCandidates agent branch q _ b _ ℓ
  | some m =>
    rw [ht, mem_slotCandidates_some] at hmem
    rw [mem_slotCandidates_some]
    refine ⟨mem_erase.2 ⟨fun e => hz ?_, hmem.1⟩, hmem.2⟩
    rw [mem_branchChoice]
    exact ⟨ℓ, by rw [ht, ← e]; rfl⟩

-- The agents of the real contracts of the first `n` slots of an assignment.
variable (agent branch q) in
private def UsedBefore {b : B} (taken : Fin (q b) → Option { x : X // branch x = b }) (n : ℕ)
    (a : I) : Prop :=
  ∃ ℓ' : Fin (q b), ℓ'.val < n ∧
    Option.map (fun m : { x : X // branch x = b } => agent m.val) (taken ℓ') = some a

-- Adding contracts of a new agent: the candidates of a slot grow, as long as the agents used by
-- the earlier slots are the old ones together with the new agent.
variable (agent branch q) in
private theorem slotCandidates_subset_of_used {Y W : Finset X} {b : B} {i : I}
    (hY : ∀ y ∈ Y, agent y ≠ i) {t t' : Fin (q b) → Option { x : X // branch x = b }}
    {ℓ : Fin (q b)} (hused : ∀ a, UsedBefore agent branch q t' ℓ.val a →
      UsedBefore agent branch q t ℓ.val a ∨ a = i) :
    slotCandidates agent branch q Y b t ℓ ⊆ slotCandidates agent branch q (Y ∪ W) b t' ℓ := by
  intro m hm
  cases m with
  | none => exact none_mem_slotCandidates agent branch q _ b t' ℓ
  | some m =>
    rw [mem_slotCandidates_some] at hm ⊢
    refine ⟨mem_union_left _ hm.1, fun ℓ' hℓ' he => ?_⟩
    rcases hused _ ⟨ℓ', hℓ', he⟩ with ⟨ℓ'', hℓ'', he''⟩ | hi
    · exact hm.2 ℓ'' hℓ'' he''
    · exact hY _ hm.1 hi

-- The agents used by the first `n` slots with the new agent's contracts are the old ones
-- together with the new agent (Kominers–Sönmez, Claim 2).
private theorem usedBefore_union {Y W : Finset X} {b : B} {i : I}
    (hY : ∀ y ∈ Y, agent y ≠ i) (hW : ∀ w ∈ W, agent w = i) (n : ℕ) :
    ∀ a, UsedBefore agent branch q (slotAssignment agent branch q slotPrio (Y ∪ W) b) n a →
      UsedBefore agent branch q (slotAssignment agent branch q slotPrio Y b) n a ∨ a = i := by
  set t := slotAssignment agent branch q slotPrio Y b with htdef
  set t' := slotAssignment agent branch q slotPrio (Y ∪ W) b with ht'def
  induction n with
  | zero =>
    rintro a ⟨ℓ', hℓ', -⟩
    omega
  | succ n ih =>
    rintro a ⟨ℓ', hℓ', he⟩
    rcases Nat.lt_or_ge ℓ'.val n with hlt | hge
    · rcases ih a ⟨ℓ', hlt, he⟩ with ⟨ℓ'', hℓ'', he''⟩ | hi
      · exact Or.inl ⟨ℓ'', by omega, he''⟩
      · exact Or.inr hi
    obtain rfl : ℓ'.val = n := by omega
    -- The slot `ℓ'` itself.
    cases ht' : t' ℓ' with
    | none => rw [ht'] at he; exact absurd he (by simp)
    | some m =>
      rw [ht'] at he
      simp only [Option.map_some, Option.some_inj] at he
      subst he
      by_cases hmi : agent m.val = i
      · exact Or.inr hmi
      by_cases hold : UsedBefore agent branch q t ℓ'.val (agent m.val)
      · obtain ⟨ℓ'', hℓ'', he''⟩ := hold
        exact Or.inl ⟨ℓ'', by omega, he''⟩
      · -- The contract was a candidate of the slot without the new agent's contracts.
        have hsub := slotCandidates_subset_of_used agent branch q (W := W) hY
          (t := t) (t' := t') (ℓ := ℓ') ih
        have hmY : m.val ∈ Y := by
          have hm : some m ∈ slotCandidates agent branch q (Y ∪ W) b t' ℓ' := by
            rw [← ht']
            exact (isSlotChoice_slotAssignment (Y ∪ W) b ℓ').1
          rw [mem_slotCandidates_some] at hm
          rcases mem_union.1 hm.1 with h | h
          · exact h
          · exact absurd (hW _ h) hmi
        have hmc : some m ∈ slotCandidates agent branch q Y b t ℓ' := by
          rw [mem_slotCandidates_some]
          exact ⟨hmY, fun ℓ'' hℓ'' he'' => hold ⟨ℓ'', hℓ'', he''⟩⟩
        have hb := slotAssignment_eq (agent := agent) (slotPrio := slotPrio) Y b ℓ'
        have hb' := slotAssignment_eq (agent := agent) (slotPrio := slotPrio) (Y ∪ W) b ℓ'
        rw [← htdef] at hb
        rw [← ht'def] at hb'
        have hweak := best_weakly_above_of_subset (slotPrio b ℓ')
          (slotCandidates_nonempty agent branch q Y b t ℓ')
          (slotCandidates_nonempty agent branch q (Y ∪ W) b t' ℓ') hsub
        rw [← hb, ← hb', ht'] at hweak
        have heq : t ℓ' = some m := by
          by_contra hne
          have hlt := best_lt (slotPrio b ℓ') _
            (slotCandidates_nonempty agent branch q Y b t ℓ') (some m) hmc
          rw [← hb] at hlt
          rcases hweak with h | h
          · exact hne h.symm
          · exact (slotPrio b ℓ').irrefl _ ((slotPrio b ℓ').trans h (hlt hne))
        exact Or.inl ⟨ℓ', by omega, by rw [heq]; rfl⟩

/-- **Adding contracts of a new agent improves every slot.** In matching with slot-specific
priorities, fix a branch $b$ with slots $s^1, \dots, s^{q_b}$ in order of precedence. In the
computation of the branch's choice $C_b(Z)$ from a set $Z$ of contracts, slot $s^\ell$ takes the
$\Pi^{s^\ell}$-maximal element of the null contract together with the contracts of $Z \cap X_b$
whose agents differ from those of the real contracts taken by $s^1, \dots, s^{\ell - 1}$; let
$c_s(Z)$ be the contract, possibly null, assigned to slot $s$, and $C_b(Z)$ the set of the real
contracts assigned to the slots of $b$.

1. If $z \in Z$ is not in $C_b(Z)$, then $c_s(Z \setminus \{z\}) = c_s(Z)$ for every slot $s$
of $b$.
2. If $Y \subseteq X_b$ contains no contract of an agent $i$, and $W \subseteq X_b$ consists of
contracts of $i$, then every slot $s$ of $b$ ranks $c_s(Y \cup W)$ weakly above $c_s(Y)$: the two
are equal, or $\Pi^s$ ranks $c_s(Y \cup W)$ strictly above $c_s(Y)$.

Here the slots of $b$ are indexed by `Fin (q b)` in precedence order, and the null contract is
`none`.

Source's version: Kominers and Sönmez prove part 1 in the form that the slots of $b$ take the same
contracts from $Y \cup \{z, z'\}$ and $Y \cup \{z\}$ when $z'$ is not chosen from
$Y \cup \{z, z'\}$, and they compare $Y \cup \{z, z'\}$ with $Y \cup \{z\}$, where $z$ and $z'$
are contracts of an agent with no contract in $Y$, instead of adding the contracts $W$ of that
agent to $Y$.

Source: S. D. Kominers and T. Sönmez, *Matching with slot-specific priorities: Theory*,
Theoretical Economics 11 (2016), 683–710, Appendix, Claim 1 in the proof of Lemma A.1 (p. 700) and
Claim 2 in the proof of Lemma 1 (pp. 700–701). -/
theorem slotAssignment_erase_and_union (b : B) :
    (∀ (Z : Finset X) (z : X), z ∈ Z → z ∉ branchChoice agent branch q slotPrio Z b →
      ∀ ℓ, slotAssignment agent branch q slotPrio (Z.erase z) b ℓ =
        slotAssignment agent branch q slotPrio Z b ℓ) ∧
    ∀ (i : I) (Y W : Finset X), (∀ y ∈ Y, branch y = b ∧ agent y ≠ i) →
      (∀ w ∈ W, branch w = b ∧ agent w = i) → ∀ ℓ,
        slotAssignment agent branch q slotPrio (Y ∪ W) b ℓ =
            slotAssignment agent branch q slotPrio Y b ℓ ∨
          (slotPrio b ℓ).lt (slotAssignment agent branch q slotPrio (Y ∪ W) b ℓ)
            (slotAssignment agent branch q slotPrio Y b ℓ) := by
  refine ⟨fun Z z _ hz ℓ => by rw [slotAssignment_erase hz], fun i Y W hY hW ℓ => ?_⟩
  have hY' : ∀ y ∈ Y, agent y ≠ i := fun y hy => (hY y hy).2
  have hW' : ∀ w ∈ W, agent w = i := fun w hw => (hW w hw).2
  have hsub := slotCandidates_subset_of_used agent branch q (W := W) hY'
    (t := slotAssignment agent branch q slotPrio Y b)
    (t' := slotAssignment agent branch q slotPrio (Y ∪ W) b) (ℓ := ℓ)
    (usedBefore_union hY' hW' ℓ.val)
  rw [slotAssignment_eq (Y := Y ∪ W), slotAssignment_eq (Y := Y)]
  exact best_weakly_above_of_subset _ _ _ hsub

end MathlibExt.GameTheory.Matching.SlotSpecificPriorities
