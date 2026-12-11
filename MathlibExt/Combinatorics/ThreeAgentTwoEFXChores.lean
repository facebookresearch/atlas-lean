/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# 2-EFX allocations of chores among three agents

For three agents with nonnegative, monotone, subadditive cost functions on a finite set of chores,
there is a partition of the chores into three bundles that is `2`-EFX: for all agents `i`, `j` and
every chore `c` in agent `i`'s bundle, agent `i`'s cost for its bundle without `c` is at most twice
its cost for agent `j`'s bundle. The proof builds a partial fair allocation from the two costliest
chores of each agent and extends it chore by chore while preserving fairness.

## Main results

* `exists_allocation_twoEFX_three_agents`
-/

open Finset

namespace AllocationProof

variable {α : Type*} [DecidableEq α]

structure Cost (α : Type*) [DecidableEq α] where
  eval : Finset α → ℝ
  nonneg : ∀ S, 0 ≤ eval S
  mono : Monotone eval
  subadd : ∀ S T, Disjoint S T → eval (S ∪ T) ≤ eval S + eval T

instance : CoeFun (Cost α) (fun _ => Finset α → ℝ) := ⟨Cost.eval⟩

def FairTo (f : Cost α) (S T : Finset α) : Prop :=
  ∀ c ∈ S, f (S.erase c) ≤ 2 * f T

namespace Cost

lemma empty_le (f : Cost α) (S : Finset α) : f ∅ ≤ f S :=
  f.mono (empty_subset S)

lemma le_double (f : Cost α) (S : Finset α) : f S ≤ 2 * f S := by
  have := f.nonneg S
  linarith

lemma singleton_le (f : Cost α) {a : α} {S : Finset α} (h : a ∈ S) :
    f {a} ≤ f S :=
  f.mono (singleton_subset_iff.mpr h)

lemma union_le (f : Cost α) (S T : Finset α) : f (S ∪ T) ≤ f S + f T := by
  have hu : S ∪ (T \ S) = S ∪ T := by
    ext x
    simp only [mem_union, mem_sdiff]
    tauto
  calc
    f (S ∪ T) = f (S ∪ (T \ S)) := congrArg f hu.symm
    _ ≤ f S + f (T \ S) := f.subadd _ _ (by
      apply disjoint_left.mpr
      intro x hx hx'
      exact (mem_sdiff.mp hx').2 hx)
    _ ≤ f S + f T := add_le_add_right (f.mono sdiff_subset) _

lemma insert_le (f : Cost α) (a : α) (S : Finset α) :
    f (insert a S) ≤ f {a} + f S := by
  simpa only [singleton_union] using f.union_le {a} S

lemma pair_le (f : Cost α) (a b : α) : f {a, b} ≤ f {a} + f {b} :=
  f.insert_le a {b}

lemma fair_of_le (f : Cost α) {S T : Finset α} (h : f S ≤ 2 * f T) :
    FairTo f S T :=
  fun c _ => (f.mono (erase_subset c S)).trans h

lemma fair_of_noenvy (f : Cost α) {S T : Finset α} (h : f S ≤ f T) :
    FairTo f S T :=
  f.fair_of_le (h.trans (f.le_double T))

lemma fair_self (f : Cost α) (S : Finset α) : FairTo f S S :=
  f.fair_of_noenvy le_rfl

lemma fair_empty (f : Cost α) (T : Finset α) : FairTo f ∅ T := by
  intro c hc
  exact False.elim (notMem_empty c hc)

lemma fair_singleton (f : Cost α) (a : α) (T : Finset α) : FairTo f {a} T := by
  intro c hc
  have he : c = a := mem_singleton.mp hc
  subst c
  simpa only [erase_singleton] using (f.empty_le T).trans (f.le_double T)

lemma fair_subsingleton (f : Cost α) {S : Finset α} (hc : S.card ≤ 1)
    (T : Finset α) : FairTo f S T := by
  intro c hcin
  have he : S.erase c = ∅ := by
    apply card_eq_zero.mp
    rw [card_erase_of_mem hcin]
    omega
  rw [he]
  exact (f.empty_le T).trans (f.le_double T)

lemma fair_small (f : Cost α) {S T : Finset α} (hc : S.card ≤ 2)
    (hb : ∀ a ∈ S, f {a} ≤ 2 * f T) : FairTo f S T := by
  intro c hcin
  have hcard : (S.erase c).card ≤ 1 := by
    rw [card_erase_of_mem hcin]
    omega
  rcases (S.erase c).eq_empty_or_nonempty with he | ⟨b, hbin⟩
  · rw [he]
    exact (f.empty_le T).trans (f.le_double T)
  · have hs : S.erase c ⊆ {b} := by
      intro a ha
      exact mem_singleton.mpr ((card_le_one.mp hcard) a ha b hbin)
    exact (f.mono hs).trans (hb b (mem_of_mem_erase hbin))

lemma fair_pair (f : Cost α) {a b : α} {T : Finset α}
    (ha : f {a} ≤ 2 * f T) (hb : f {b} ≤ 2 * f T) : FairTo f {a, b} T := by
  apply f.fair_small card_le_two
  intro x hx
  rcases mem_insert.mp hx with rfl | hx
  · exact ha
  · have he := mem_singleton.mp hx
    subst x
    exact hb

lemma fair_mono_right (f : Cost α) {S T U : Finset α}
    (h : FairTo f S T) (htu : T ⊆ U) : FairTo f S U := by
  intro c hc
  exact (h c hc).trans (mul_le_mul_of_nonneg_left (f.mono htu) (by norm_num))

end Cost

abbrev Bundles (α : Type*) := Fin 3 → Finset α

def Partial (M : Finset α) (X : Bundles α) : Prop :=
  (∀ i, X i ⊆ M) ∧ ∀ i j, i ≠ j → Disjoint (X i) (X j)

def Fair (C : Fin 3 → Cost α) (X : Bundles α) : Prop :=
  ∀ i j, FairTo (C i) (X i) (X j)

def Unallocated (X : Bundles α) (b : α) : Prop := ∀ i, b ∉ X i

instance (X : Bundles α) (b : α) : Decidable (Unallocated X b) :=
  inferInstanceAs (Decidable (∀ i, b ∉ X i))

def Dominated (f : Cost α) (M : Finset α) (X : Bundles α) : Prop :=
  ∃ j k : Fin 3, j ≠ k ∧
    ∀ b ∈ M, Unallocated X b → f {b} ≤ f (X j) ∧ f {b} ≤ f (X k)

def Seed (C : Fin 3 → Cost α) (M : Finset α) : Prop :=
  ∃ X : Bundles α, Partial M X ∧ Fair C X ∧ ∀ i, Dominated (C i) M X

def Complete (C : Fin 3 → Cost α) (M : Finset α) : Prop :=
  ∃ X : Bundles α, Partial M X ∧ (∀ b ∈ M, ∃ i, b ∈ X i) ∧ Fair C X

def TopTwo (f : Cost α) (M : Finset α) (a b : α) : Prop :=
  a ∈ M ∧ b ∈ M ∧ a ≠ b ∧
    ∀ x ∈ M, x ≠ a → x ≠ b → f {x} ≤ f {a} ∧ f {x} ≤ f {b}

lemma topTwo_symm {f : Cost α} {M : Finset α} {a b : α}
    (h : TopTwo f M a b) : TopTwo f M b a := by
  refine ⟨h.2.1, h.1, h.2.2.1.symm, ?_⟩
  intro x hx hxb hxa
  exact (h.2.2.2 x hx hxa hxb).symm

lemma exists_topTwo (f : Cost α) (M : Finset α) (hc : 2 ≤ M.card) :
    ∃ a b, TopTwo f M a b := by
  have hn : M.Nonempty := card_pos.mp (by omega)
  obtain ⟨a, ha, hmax⟩ := exists_max_image M (fun x => f {x}) hn
  have hn' : (M.erase a).Nonempty := by
    apply card_pos.mp
    rw [card_erase_of_mem ha]
    omega
  obtain ⟨b, hb, hmax'⟩ := exists_max_image (M.erase a) (fun x => f {x}) hn'
  refine ⟨a, b, ha, mem_of_mem_erase hb, (ne_of_mem_erase hb).symm, ?_⟩
  intro x hx hxa _
  exact ⟨hmax x hx, hmax' x (mem_erase.mpr ⟨hxa, hx⟩)⟩

lemma topTwo_dominates {f : Cost α} {M : Finset α} {a b : α}
    (h : TopTwo f M a b) {X : Bundles α} {j k : Fin 3}
    (hjk : j ≠ k) (ha : a ∈ X j) (hb : b ∈ X k) : Dominated f M X := by
  refine ⟨j, k, hjk, ?_⟩
  intro x hx hu
  have hxa : x ≠ a := by intro he; subst x; exact hu j ha
  have hxb : x ≠ b := by intro he; subst x; exact hu k hb
  have ht := h.2.2.2 x hx hxa hxb
  exact ⟨ht.1.trans (f.singleton_le ha), ht.2.trans (f.singleton_le hb)⟩

lemma topTwo_reorient {f : Cost α} {M : Finset α} {a b x : α}
    (h : TopTwo f M a b) (hx : x ∈ ({a, b} : Finset α)) :
    ∃ y, TopTwo f M x y := by
  rcases mem_insert.mp hx with rfl | hx
  · exact ⟨b, h⟩
  · have he := mem_singleton.mp hx
    subst x
    exact ⟨a, topTwo_symm h⟩

lemma topTwo_reorient_both {f g : Cost α} {M : Finset α} {a b x : α}
    (hf : TopTwo f M a b) (hg : TopTwo g M a b) (hx : x ∈ ({a, b} : Finset α)) :
    ∃ y, TopTwo f M x y ∧ TopTwo g M x y := by
  rcases mem_insert.mp hx with rfl | hx
  · exact ⟨b, hf, hg⟩
  · have he := mem_singleton.mp hx
    subst x
    exact ⟨a, topTwo_symm hf, topTwo_symm hg⟩

lemma topTwo_fair {f : Cost α} {M S T : Finset α} {a b : α}
    (h : TopTwo f M a b) (hs : S ⊆ M) (hc : S.card ≤ 2)
    (ha : a ∉ S) (hb : b ∉ S) (ht : a ∈ T ∨ b ∈ T) : FairTo f S T := by
  apply f.fair_small hc
  intro x hx
  have hxa : x ≠ a := by intro he; subst x; exact ha hx
  have hxb : x ≠ b := by intro he; subst x; exact hb hx
  have hh := h.2.2.2 x (hs hx) hxa hxb
  rcases ht with ht | ht
  · exact (hh.1.trans (f.singleton_le ht)).trans (f.le_double T)
  · exact (hh.2.trans (f.singleton_le ht)).trans (f.le_double T)

lemma fair_three (C : Fin 3 → Cost α) (A B D : Finset α)
    (h01 : FairTo (C 0) A B) (h02 : FairTo (C 0) A D)
    (h10 : FairTo (C 1) B A) (h12 : FairTo (C 1) B D)
    (h20 : FairTo (C 2) D A) (h21 : FairTo (C 2) D B) :
    Fair C ![A, B, D] := by
  intro i j
  fin_cases i <;> fin_cases j
  · exact (C 0).fair_self A
  · exact h01
  · exact h02
  · exact h10
  · exact (C 1).fair_self B
  · exact h12
  · exact h20
  · exact h21
  · exact (C 2).fair_self D

omit [DecidableEq α] in
lemma partial_three (M A B D : Finset α) (ha : A ⊆ M) (hb : B ⊆ M) (hd : D ⊆ M)
    (hab : Disjoint A B) (had : Disjoint A D) (hbd : Disjoint B D) :
    Partial M ![A, B, D] := by
  constructor
  · intro i
    fin_cases i
    · exact ha
    · exact hb
    · exact hd
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact False.elim (hij rfl)
    · exact hab
    · exact had
    · exact hab.symm
    · exact False.elim (hij rfl)
    · exact hbd
    · exact had.symm
    · exact hbd.symm
    · exact False.elim (hij rfl)

lemma dominated_of_complete (f : Cost α) {M : Finset α} {X : Bundles α}
    (h : ∀ b ∈ M, ∃ i, b ∈ X i) : Dominated f M X := by
  refine ⟨0, 1, by omega, ?_⟩
  intro b hb hu
  obtain ⟨i, hi⟩ := h b hb
  exact False.elim (hu i hi)

lemma seed_of_complete {C : Fin 3 → Cost α} {M : Finset α}
    (h : Complete C M) : Seed C M := by
  obtain ⟨X, hp, hc, hf⟩ := h
  exact ⟨X, hp, hf, fun i => dominated_of_complete (C i) hc⟩

lemma seed_reindex {C : Fin 3 → Cost α} {M : Finset α} (e : Equiv.Perm (Fin 3))
    (h : Seed (fun i => C (e i)) M) : Seed C M := by
  obtain ⟨X, hp, hf, hd⟩ := h
  refine ⟨fun i => X (e.symm i), ⟨fun i => hp.1 _, ?_⟩, ?_, ?_⟩
  · intro i j hij
    exact hp.2 _ _ (fun he => hij (e.symm.injective he))
  · intro i j
    simpa only [e.apply_symm_apply] using hf (e.symm i) (e.symm j)
  · intro i
    obtain ⟨j, k, hjk, hk⟩ := hd (e.symm i)
    refine ⟨e j, e k, fun he => hjk (e.injective he), ?_⟩
    intro b hb hu
    have hu' : Unallocated X b := by
      intro t
      simpa only [e.symm_apply_apply] using hu (e t)
    simpa only [e.apply_symm_apply, e.symm_apply_apply] using hk b hb hu'

lemma seed_small (C : Fin 3 → Cost α) (M : Finset α) (hc : M.card ≤ 1) : Seed C M := by
  apply seed_of_complete
  refine ⟨![M, ∅, ∅], ?_, ?_, ?_⟩
  · exact partial_three M M ∅ ∅ (Subset.refl _) (empty_subset _) (empty_subset _)
      (disjoint_empty_right _) (disjoint_empty_right _) (disjoint_empty_left _)
  · intro b hb
    exact ⟨0, hb⟩
  · exact fair_three C M ∅ ∅ ((C 0).fair_subsingleton hc _) ((C 0).fair_subsingleton hc _)
      ((C 1).fair_empty _) ((C 1).fair_empty _) ((C 2).fair_empty _) ((C 2).fair_empty _)

lemma seed_common (C : Fin 3 → Cost α) {M : Finset α} {a b : α}
    (h : ∀ i, TopTwo (C i) M a b) : Seed C M := by
  have h0 := h 0
  refine ⟨![{a}, {b}, ∅], ?_, ?_, ?_⟩
  · exact partial_three M {a} {b} ∅ (singleton_subset_iff.mpr h0.1)
      (singleton_subset_iff.mpr h0.2.1) (empty_subset _)
      (disjoint_singleton.mpr h0.2.2.1) (disjoint_empty_right _) (disjoint_empty_right _)
  · exact fair_three C {a} {b} ∅ ((C 0).fair_singleton _ _) ((C 0).fair_singleton _ _)
      ((C 1).fair_singleton _ _) ((C 1).fair_singleton _ _)
      ((C 2).fair_empty _) ((C 2).fair_empty _)
  · intro i
    exact topTwo_dominates (h i) (j := 0) (k := 1) (by omega)
      (mem_singleton_self _) (mem_singleton_self _)

omit [DecidableEq α] in
lemma orient_two {a b p q : α} (hab : a ≠ b) (hpq : p ≠ q) :
    (p ≠ a ∧ q ≠ b) ∨ (q ≠ a ∧ p ≠ b) := by
  by_cases hpa : p = a
  · right
    subst p
    exact ⟨hpq.symm, hab⟩
  · by_cases hqb : q = b
    · right
      subst q
      exact ⟨hab.symm, hpq⟩
    · exact Or.inl ⟨hpa, hqb⟩

lemma seed_shared_oriented (C : Fin 3 → Cost α) {M : Finset α} {a b c u v : α}
    (h0 : TopTwo (C 0) M a b) (h1 : TopTwo (C 1) M a c)
    (h2 : TopTwo (C 2) M u v) (hbc : b ≠ c) (hub : u ≠ b) (hvc : v ≠ c) :
    Seed C M := by
  let A : Finset α := insert c ({u} \ {a})
  let B : Finset α := insert b ({v} \ {a})
  have hab := h0.2.2.1
  have hac := h1.2.2.1
  have huv := h2.2.2.1
  have hA : ∀ x, x ∈ A ↔ x = c ∨ x = u ∧ x ≠ a := by
    intro x
    simp only [A, mem_insert, mem_sdiff, mem_singleton]
  have hB : ∀ x, x ∈ B ↔ x = b ∨ x = v ∧ x ≠ a := by
    intro x
    simp only [B, mem_insert, mem_sdiff, mem_singleton]
  have hcA : c ∈ A := mem_insert_self _ _
  have hbB : b ∈ B := mem_insert_self _ _
  have haA : a ∉ A := by simp only [hA]; tauto
  have hbA : b ∉ A := by simp only [hA]; tauto
  have haB : a ∉ B := by simp only [hB]; tauto
  have hcB : c ∉ B := by simp only [hB]; tauto
  have hAM : A ⊆ M := by
    intro x hx
    rcases (hA x).mp hx with rfl | ⟨rfl, _⟩
    · exact h1.2.1
    · exact h2.1
  have hBM : B ⊆ M := by
    intro x hx
    rcases (hB x).mp hx with rfl | ⟨rfl, _⟩
    · exact h0.2.1
    · exact h2.2.1
  have hAc : A.card ≤ 2 := by
    apply (card_le_card (t := ({c, u} : Finset α)) ?_).trans card_le_two
    intro x hx
    rcases (hA x).mp hx with rfl | ⟨rfl, _⟩ <;> simp
  have hBc : B.card ≤ 2 := by
    apply (card_le_card (t := ({b, v} : Finset α)) ?_).trans card_le_two
    intro x hx
    rcases (hB x).mp hx with rfl | ⟨rfl, _⟩ <;> simp
  have hAB : Disjoint A B := by
    apply disjoint_left.mpr
    intro x hx hy
    rcases (hA x).mp hx with rfl | ⟨rfl, hne⟩
    · exact hcB hy
    · rcases (mem_insert.mp hy) with he | hy
      · exact hub he
      · exact huv (mem_singleton.mp (mem_sdiff.mp hy).1)
  refine ⟨![A, B, {a}], ?_, ?_, ?_⟩
  · exact partial_three M A B {a} hAM hBM (singleton_subset_iff.mpr h0.1) hAB
      (disjoint_singleton_right.mpr haA) (disjoint_singleton_right.mpr haB)
  · exact fair_three C A B {a}
      (topTwo_fair h0 hAM hAc haA hbA (Or.inr hbB))
      (topTwo_fair h0 hAM hAc haA hbA (Or.inl (mem_singleton_self _)))
      (topTwo_fair h1 hBM hBc haB hcB (Or.inr hcA))
      (topTwo_fair h1 hBM hBc haB hcB (Or.inl (mem_singleton_self _)))
      ((C 2).fair_singleton _ _) ((C 2).fair_singleton _ _)
  · intro i
    fin_cases i
    · exact topTwo_dominates h0 (j := 2) (k := 1) (by omega) (mem_singleton_self _) hbB
    · exact topTwo_dominates h1 (j := 2) (k := 0) (by omega) (mem_singleton_self _) hcA
    · by_cases hua : u = a
      · have hvB : v ∈ B := (hB v).mpr (Or.inr ⟨rfl, by intro he; exact huv (hua.trans he.symm)⟩)
        exact topTwo_dominates h2 (j := 2) (k := 1) (by omega)
          (mem_singleton.mpr hua) hvB
      · have huA : u ∈ A := (hA u).mpr (Or.inr ⟨rfl, hua⟩)
        by_cases hva : v = a
        · exact topTwo_dominates h2 (j := 0) (k := 2) (by omega) huA (mem_singleton.mpr hva)
        · exact topTwo_dominates h2 (j := 0) (k := 1) (by omega) huA
            ((hB v).mpr (Or.inr ⟨rfl, hva⟩))

lemma seed_shared (C : Fin 3 → Cost α) {M : Finset α} {a b c p q : α}
    (h0 : TopTwo (C 0) M a b) (h1 : TopTwo (C 1) M a c)
    (h2 : TopTwo (C 2) M p q) (hbc : b ≠ c) : Seed C M := by
  rcases orient_two hbc h2.2.2.1 with ⟨hpb, hqc⟩ | ⟨hqb, hpc⟩
  · exact seed_shared_oriented C h0 h1 h2 hbc hpb hqc
  · exact seed_shared_oriented C h0 h1 (topTwo_symm h2) hbc hqb hpc

def Separated (M : Finset α) (a b u v : α) (D : Finset α) : Prop :=
  (a ∈ M ∧ b ∈ M ∧ u ∈ M ∧ v ∈ M ∧ D ⊆ M) ∧
  (a ≠ b ∧ a ≠ u ∧ a ≠ v ∧ b ≠ u ∧ b ≠ v ∧ u ≠ v) ∧
  (a ∉ D ∧ b ∉ D ∧ u ∉ D ∧ v ∉ D)

omit [DecidableEq α] in
lemma separated_swap_ab {M : Finset α} {a b u v : α} {D : Finset α}
    (h : Separated M a b u v D) : Separated M b a u v D := by
  rcases h with ⟨hm, hn, hd⟩
  exact ⟨⟨hm.2.1, hm.1, hm.2.2⟩,
    ⟨hn.1.symm, hn.2.2.2.1, hn.2.2.2.2.1, hn.2.1, hn.2.2.1, hn.2.2.2.2.2⟩,
    ⟨hd.2.1, hd.1, hd.2.2⟩⟩

omit [DecidableEq α] in
lemma separated_swap_uv {M : Finset α} {a b u v : α} {D : Finset α}
    (h : Separated M a b u v D) : Separated M a b v u D := by
  rcases h with ⟨⟨ha, hb, hu, hv, hm⟩, ⟨hab, hau, hav, hbu, hbv, huv⟩, ⟨hda, hdb, hdu, hdv⟩⟩
  exact ⟨⟨ha, hb, hv, hu, hm⟩, ⟨hab, hav, hau, hbv, hbu, huv.symm⟩, ⟨hda, hdb, hdv, hdu⟩⟩

omit [DecidableEq α] in
lemma separated_subset {M : Finset α} {a b u v : α} {D E : Finset α}
    (h : Separated M a b u v D) (he : E ⊆ D) : Separated M a b u v E := by
  exact ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2.1, he.trans h.1.2.2.2.2⟩,
    h.2.1, ⟨fun hx => h.2.2.1 (he hx), fun hx => h.2.2.2.1 (he hx),
      fun hx => h.2.2.2.2.1 (he hx), fun hx => h.2.2.2.2.2 (he hx)⟩⟩

lemma separated_one (M : Finset α) (a b u v : α) (D : Finset α)
    (h : Separated M a b u v D) : Partial M ![{a, v}, insert u D, {b}] := by
  rcases h with ⟨⟨ha, hb, hu, hv, hm⟩, ⟨hab, hau, hav, hbu, hbv, huv⟩, ⟨hda, hdb, hdu, hdv⟩⟩
  apply partial_three
  · simp only [insert_subset_iff, singleton_subset_iff]
    exact ⟨ha, hv⟩
  · exact insert_subset hu hm
  · exact singleton_subset_iff.mpr hb
  · simp [hau.symm, hda, huv, hdv]
  · simp [disjoint_singleton_right, hab.symm, hbv]
  · simp [disjoint_singleton_right, hbu, hdb]

lemma separated_two (M : Finset α) (a b u v : α) (D : Finset α)
    (h : Separated M a b u v D) : Partial M ![{a, u}, {b, v}, D] := by
  rcases h with ⟨⟨ha, hb, hu, hv, hm⟩, ⟨hab, hau, hav, hbu, hbv, huv⟩, ⟨hda, hdb, hdu, hdv⟩⟩
  apply partial_three
  · simp only [insert_subset_iff, singleton_subset_iff]
    exact ⟨ha, hu⟩
  · simp only [insert_subset_iff, singleton_subset_iff]
    exact ⟨hb, hv⟩
  · exact hm
  · simp [hab.symm, hav.symm, hbu, huv.symm]
  · simp [disjoint_insert_left, disjoint_singleton_left, hda, hdu]
  · simp [disjoint_insert_left, disjoint_singleton_left, hdb, hdv]

omit [DecidableEq α] in
lemma partial_swap01 {M : Finset α} {A B D : Finset α}
    (h : Partial M ![A, B, D]) : Partial M ![B, A, D] := by
  exact partial_three M B A D (h.1 1) (h.1 0) (h.1 2)
    (h.2 1 0 (by omega)) (h.2 1 2 (by omega)) (h.2 0 2 (by omega))

omit [DecidableEq α] in
lemma partial_mono {M : Finset α} {X Y : Bundles α} (h : Partial M X)
    (hs : ∀ i, Y i ⊆ X i) : Partial M Y := by
  exact ⟨fun i => (hs i).trans (h.1 i),
    fun i j hij => (h.2 i j hij).mono (hs i) (hs j)⟩

lemma separated_three (M : Finset α) (a b u v : α) (D : Finset α)
    (h : Separated M a b u v D) : Partial M ![D, {a, u}, {b}] := by
  have hp := separated_one M a b v u D (separated_swap_uv h)
  apply partial_swap01
  apply partial_mono hp
  intro i
  fin_cases i
  · exact Subset.refl _
  · exact subset_insert _ _
  · exact Subset.refl _

lemma topTwo_outside {f : Cost α} {M : Finset α} {a b x : α}
    (h : TopTwo f M a b) (hx : x ∈ M) (hxa : x ≠ a) (hxb : x ≠ b) :
    f {x} ≤ f {b} := (h.2.2.2 x hx hxa hxb).2

lemma topTwo_below_second {f : Cost α} {M : Finset α} {a b x : α}
    (h : TopTwo f M a b) (hx : x ∈ M) (hxa : x ≠ a) : f {x} ≤ f {b} := by
  by_cases hxb : x = b
  · subst x
    exact le_rfl
  · exact topTwo_outside h hx hxa hxb

lemma threshold_subset (f : Cost α) (R : Finset α) (u : α) (t : ℝ)
    (hsmall : f {u} < t) (hbig : t ≤ f (insert u R))
    (hsingle : ∀ x ∈ R, f {x} ≤ t) :
    ∃ D ⊆ R, t ≤ f (insert u D) ∧ f (insert u D) ≤ 2 * t := by
  classical
  let Q := R.powerset.filter (fun D => t ≤ f (insert u D))
  have hr : R ∈ Q := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), hbig⟩
  obtain ⟨D, hd, hmin⟩ := exists_min_image Q Finset.card ⟨R, hr⟩
  have hdr : D ⊆ R := mem_powerset.mp (mem_filter.mp hd).1
  have hdt : t ≤ f (insert u D) := (mem_filter.mp hd).2
  have hne : D.Nonempty := by
    apply nonempty_iff_ne_empty.mpr
    intro he
    subst D
    simpa only [insert_empty_eq] using (not_le.mpr hsmall) hdt
  obtain ⟨d, hdin⟩ := hne
  have hlt : f (insert u (D.erase d)) < t := by
    by_contra hn
    have hh : D.erase d ∈ Q := mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset _ _).trans hdr), le_of_not_gt hn⟩
    have hh' := hmin _ hh
    have := card_erase_lt_of_mem hdin
    omega
  have he : insert u D = insert d (insert u (D.erase d)) := by
    rw [insert_comm, insert_erase hdin]
  refine ⟨D, hdr, hdt, ?_⟩
  calc
    f (insert u D) = f (insert d (insert u (D.erase d))) := congrArg f he
    _ ≤ f {d} + f (insert u (D.erase d)) := f.insert_le _ _
    _ ≤ 2 * t := by have := hsingle d (hdr hdin); linarith

lemma separated_cover_one {M : Finset α} {a b u v : α} {R : Finset α}
    (hc : ∀ x ∈ M, x = a ∨ x = b ∨ x = u ∨ x = v ∨ x ∈ R) :
    ∀ x ∈ M, ∃ i : Fin 3, x ∈ (![insert u R, {a, v}, {b}] : Bundles α) i := by
  intro x hx
  rcases hc x hx with rfl | rfl | rfl | rfl | hx
  · exact ⟨1, by simp⟩
  · exact ⟨2, by simp⟩
  · exact ⟨0, mem_insert_self _ _⟩
  · exact ⟨1, by simp⟩
  · exact ⟨0, mem_insert_of_mem hx⟩

lemma separated_cover_all {M : Finset α} {a b u v : α} {R : Finset α}
    (hc : ∀ x ∈ M, x = a ∨ x = b ∨ x = u ∨ x = v ∨ x ∈ R) :
    ∀ x ∈ M, ∃ i : Fin 3, x ∈ (![ {a}, insert v (insert u R), {b}] : Bundles α) i := by
  intro x hx
  rcases hc x hx with rfl | rfl | rfl | rfl | hx
  · exact ⟨0, mem_singleton_self _⟩
  · exact ⟨2, mem_singleton_self _⟩
  · exact ⟨1, mem_insert_of_mem (mem_insert_self _ _)⟩
  · exact ⟨1, mem_insert_self _ _⟩
  · exact ⟨1, mem_insert_of_mem (mem_insert_of_mem hx)⟩

lemma isolated_full (C : Fin 3 → Cost α) {M R : Finset α} {a b u v : α}
    (hs : Separated M a b u v R)
    (hc : ∀ x ∈ M, x = a ∨ x = b ∨ x = u ∨ x = v ∨ x ∈ R)
    (_h0 : TopTwo (C 0) M a b) (h1 : TopTwo (C 1) M a b)
    (h0a : C 0 (insert u R) ≤ C 0 {a}) (h0b : C 0 (insert u R) ≤ C 0 {b})
    (h1ab : C 1 {a} ≤ C 1 {b}) : Complete C M := by
  have hva : C 1 {v} ≤ C 1 {a} :=
    (h1.2.2.2 v hs.1.2.2.2.1 hs.2.1.2.2.1.symm hs.2.1.2.2.2.2.1.symm).1
  by_cases hfair : C 1 {a} ≤ 2 * C 1 (insert u R)
  · refine ⟨![insert u R, {a, v}, {b}], partial_swap01 (separated_one _ _ _ _ _ _ hs),
      separated_cover_one hc, ?_⟩
    apply fair_three
    · exact (C 0).fair_of_noenvy (h0a.trans ((C 0).singleton_le (by simp)))
    · exact (C 0).fair_of_noenvy h0b
    · exact (C 1).fair_pair hfair (hva.trans hfair)
    · exact (C 1).fair_pair (h1ab.trans ((C 1).le_double _))
        ((hva.trans h1ab).trans ((C 1).le_double _))
    · exact (C 2).fair_singleton _ _
    · exact (C 2).fair_singleton _ _
  · have hlt : 2 * C 1 (insert u R) < C 1 {a} := lt_of_not_ge hfair
    have ht : C 1 (insert v (insert u R)) ≤ 2 * C 1 {a} := by
      have hh := (C 1).insert_le v (insert u R)
      have hn := (C 1).nonneg (insert u R)
      linarith
    refine ⟨![{a}, insert v (insert u R), {b}], ?_, separated_cover_all hc, ?_⟩
    · rcases hs with ⟨⟨ha, hb, hu, hv, hm⟩, ⟨hab, hau, hav, hbu, hbv, huv⟩,
        ⟨hda, hdb, hdu, hdv⟩⟩
      apply partial_three
      · exact singleton_subset_iff.mpr ha
      · exact insert_subset hv (insert_subset hu hm)
      · exact singleton_subset_iff.mpr hb
      · simp [disjoint_singleton_left, hav, hau, hda]
      · exact disjoint_singleton.mpr hab
      · simp [disjoint_singleton_right, hbv, hbu, hdb]
    · exact fair_three C {a} (insert v (insert u R)) {b}
        ((C 0).fair_singleton _ _) ((C 0).fair_singleton _ _)
        ((C 1).fair_of_le ht)
        ((C 1).fair_of_le (ht.trans (mul_le_mul_of_nonneg_left h1ab (by norm_num))))
        ((C 2).fair_singleton _ _) ((C 2).fair_singleton _ _)

def SplitAt (X : Bundles α) (a b : α) : Prop :=
  ∃ j k : Fin 3, j ≠ k ∧ a ∈ X j ∧ b ∈ X k

lemma seed_splits (C : Fin 3 → Cost α) {M : Finset α} {X : Bundles α} {a b u v : α}
    (h0 : TopTwo (C 0) M a b) (h1 : TopTwo (C 1) M a b)
    (h2 : TopTwo (C 2) M u v) (hp : Partial M X) (hf : Fair C X)
    (hab : SplitAt X a b) (huv : SplitAt X u v) : Seed C M := by
  refine ⟨X, hp, hf, ?_⟩
  obtain ⟨j, k, hjk, hj, hk⟩ := hab
  obtain ⟨r, s, hrs, hr, hs⟩ := huv
  intro i
  fin_cases i
  · exact topTwo_dominates h0 hjk hj hk
  · exact topTwo_dominates h1 hjk hj hk
  · exact topTwo_dominates h2 hrs hr hs

lemma topTwo_threshold_dominates {f : Cost α} {M D : Finset α} {p q : α}
    (h : TopTwo f M p q) (hqp : f {q} ≤ f {p}) {X : Bundles α} {j k : Fin 3}
    (hjk : j ≠ k) (hp : p ∈ X j) (hD : D ⊆ X k) (hbig : f {q} ≤ f D) :
    Dominated f M X := by
  refine ⟨j, k, hjk, ?_⟩
  intro x hx hu
  have hxp : x ≠ p := by intro he; subst x; exact hu j hp
  have hxq := topTwo_below_second h hx hxp
  exact ⟨(hxq.trans hqp).trans (f.singleton_le hp),
    (hxq.trans hbig).trans (f.mono hD)⟩

lemma isolated_initial (C : Fin 3 → Cost α) {M D : Finset α} {a b u v : α}
    (hs : Separated M a b u v D)
    (h0 : TopTwo (C 0) M a b) (h1 : TopTwo (C 1) M a b)
    (h2 : TopTwo (C 2) M u v) (hba : C 0 {b} ≤ C 0 {a})
    (hbU : C 0 {b} ≤ 2 * C 0 (insert u D))
    (hU : C 1 (insert u D) ≤ C 1 {b, v})
    (hUa : C 1 (insert u D) ≤ 2 * C 1 {a}) : Seed C M := by
  have hvb : C 0 {v} ≤ C 0 {b} :=
    topTwo_outside h0 hs.1.2.2.2.1 hs.2.1.2.2.1.symm hs.2.1.2.2.2.2.1.symm
  apply seed_splits C h0 h1 h2 (separated_one _ _ _ _ _ _ (separated_swap_ab hs))
  · exact fair_three C {b, v} (insert u D) {a}
      ((C 0).fair_pair hbU (hvb.trans hbU))
      ((C 0).fair_pair (hba.trans ((C 0).le_double _))
        ((hvb.trans hba).trans ((C 0).le_double _)))
      ((C 1).fair_of_noenvy hU) ((C 1).fair_of_le hUa)
      ((C 2).fair_singleton _ _) ((C 2).fair_singleton _ _)
  · exact ⟨2, 0, by omega, mem_singleton_self _, by simp⟩
  · exact ⟨1, 0, by omega, mem_insert_self _ _, by simp⟩

lemma isolated_exchange (C : Fin 3 → Cost α) {M D : Finset α} {a b u v : α}
    (hs : Separated M a b u v D)
    (h0 : TopTwo (C 0) M a b) (h1 : TopTwo (C 1) M a b)
    (h2 : TopTwo (C 2) M u v)
    (hU0a : C 0 (insert u D) ≤ 2 * C 0 {a})
    (hU0b : C 0 (insert u D) ≤ 2 * C 0 {b})
    (hab : C 1 {a} ≤ C 1 {b}) (haU : C 1 {a} ≤ C 1 (insert u D)) : Seed C M := by
  have hva : C 1 {v} ≤ C 1 {a} :=
    (h1.2.2.2 v hs.1.2.2.2.1 hs.2.1.2.2.1.symm hs.2.1.2.2.2.2.1.symm).1
  apply seed_splits C h0 h1 h2 (partial_swap01 (separated_one _ _ _ _ _ _ hs))
  · exact fair_three C (insert u D) {a, v} {b}
      ((C 0).fair_of_le (hU0a.trans (mul_le_mul_of_nonneg_left
        ((C 0).singleton_le (by simp)) (by norm_num))))
      ((C 0).fair_of_le hU0b)
      ((C 1).fair_pair (haU.trans ((C 1).le_double _))
        ((hva.trans haU).trans ((C 1).le_double _)))
      ((C 1).fair_pair (hab.trans ((C 1).le_double _))
        ((hva.trans hab).trans ((C 1).le_double _)))
      ((C 2).fair_singleton _ _) ((C 2).fair_singleton _ _)
  · exact ⟨1, 2, by omega, by simp, mem_singleton_self _⟩
  · exact ⟨0, 1, by omega, mem_insert_self _ _, by simp⟩

lemma isolated_large_D (C : Fin 3 → Cost α) {M D : Finset α} {a b p q : α}
    (hs : Separated M a b p q D)
    (h0 : TopTwo (C 0) M a b) (h1 : TopTwo (C 1) M a b)
    (h2 : TopTwo (C 2) M p q)
    (hba : C 0 {b} ≤ C 0 {a}) (hab : C 1 {a} ≤ C 1 {b})
    (hD0 : C 0 D ≤ 2 * C 0 {b}) (hD1 : C 1 {a} ≤ 2 * C 1 D)
    (hqp : C 2 {q} ≤ C 2 {p}) (hD2 : C 2 {q} ≤ C 2 D) : Seed C M := by
  have hpa : C 1 {p} ≤ C 1 {a} :=
    (h1.2.2.2 p hs.1.2.2.1 hs.2.1.2.1.symm hs.2.1.2.2.2.1.symm).1
  refine ⟨![D, {a, p}, {b}], separated_three _ _ _ _ _ _ hs, ?_, ?_⟩
  · exact fair_three C D {a, p} {b}
      ((C 0).fair_of_le (hD0.trans (mul_le_mul_of_nonneg_left
        (hba.trans ((C 0).singleton_le (by simp))) (by norm_num))))
      ((C 0).fair_of_le hD0)
      ((C 1).fair_pair hD1 (hpa.trans hD1))
      ((C 1).fair_pair (hab.trans ((C 1).le_double _))
        ((hpa.trans hab).trans ((C 1).le_double _)))
      ((C 2).fair_singleton _ _) ((C 2).fair_singleton _ _)
  · intro i
    fin_cases i
    · exact topTwo_dominates h0 (j := 1) (k := 2) (by omega) (by simp) (mem_singleton_self _)
    · exact topTwo_dominates h1 (j := 1) (k := 2) (by omega) (by simp) (mem_singleton_self _)
    · exact topTwo_threshold_dominates h2 hqp (j := 1) (k := 0) (by omega)
        (by simp) (Subset.refl _) hD2

lemma isolated_threshold (C : Fin 3 → Cost α) {M D : Finset α} {a b u v : α}
    (hs : Separated M a b u v D)
    (h0 : TopTwo (C 0) M a b) (h1 : TopTwo (C 1) M a b)
    (h2 : TopTwo (C 2) M u v)
    (hba : C 0 {b} ≤ C 0 {a}) (hsmall : 2 * C 0 {u} < C 0 {b})
    (hlo : C 0 {b} ≤ C 0 (insert u D))
    (hhi : C 0 (insert u D) ≤ 2 * C 0 {b}) : Seed C M := by
  have hhiA : C 0 (insert u D) ≤ 2 * C 0 {a} :=
    hhi.trans (mul_le_mul_of_nonneg_left hba (by norm_num))
  have hv1 := h1.2.2.2 v hs.1.2.2.2.1 hs.2.1.2.2.1.symm hs.2.1.2.2.2.2.1.symm
  have hu1 := h1.2.2.2 u hs.1.2.2.1 hs.2.1.2.1.symm hs.2.1.2.2.2.1.symm
  have hlo' : C 0 {b} ≤ 2 * C 0 (insert u D) := hlo.trans ((C 0).le_double _)
  by_cases hsame : C 1 {b} ≤ C 1 {a}
  · by_cases hU : C 1 (insert u D) ≤ C 1 {b, v}
    · apply isolated_initial C hs h0 h1 h2 hba hlo' hU
      have hh := (C 1).pair_le b v
      have hval : C 1 {v} ≤ C 1 {a} := hv1.2.trans hsame
      linarith
    · apply isolated_exchange C (separated_swap_ab hs) (topTwo_symm h0)
        (topTwo_symm h1) h2 hhi hhiA hsame
      exact ((C 1).singleton_le (by simp : b ∈ ({b, v} : Finset α))).trans (le_of_not_ge hU)
  · have hab : C 1 {a} ≤ C 1 {b} := le_of_not_ge hsame
    by_cases hU : C 1 (insert u D) ≤ C 1 {b, v}
    · by_cases hUa : C 1 (insert u D) ≤ 2 * C 1 {a}
      · exact isolated_initial C hs h0 h1 h2 hba hlo' hU hUa
      · have hD1 : C 1 {a} ≤ 2 * C 1 D := by
          have hu := (C 1).insert_le u D
          have hn := (C 1).nonneg D
          have hbig := lt_of_not_ge hUa
          linarith [hu1.1]
        have hD0low : C 0 {b} ≤ 2 * C 0 D := by
          have hu := (C 0).insert_le u D
          linarith
        have hD0hi : C 0 D ≤ 2 * C 0 {b} := ((C 0).mono (subset_insert _ _)).trans hhi
        by_cases hDu : C 2 D ≤ C 2 {u}
        · by_cases hDv : C 2 D ≤ C 2 {v}
          · apply seed_splits C h0 h1 h2 (separated_two _ _ _ _ _ _ (separated_swap_ab hs))
            · have hu0 := h0.2.2.2 u hs.1.2.2.1 hs.2.1.2.1.symm hs.2.1.2.2.2.1.symm
              exact fair_three C {b, u} {a, v} D
                ((C 0).fair_pair
                  ((hba.trans ((C 0).singleton_le (by simp))).trans ((C 0).le_double _))
                  (((hu0.2.trans hba).trans ((C 0).singleton_le (by simp))).trans
                    ((C 0).le_double _)))
                ((C 0).fair_pair hD0low (hu0.2.trans hD0low))
                ((C 1).fair_pair
                  ((hab.trans ((C 1).singleton_le (by simp))).trans ((C 1).le_double _))
                  (((hv1.1.trans hab).trans ((C 1).singleton_le (by simp))).trans
                    ((C 1).le_double _)))
                ((C 1).fair_pair hD1 (hv1.1.trans hD1))
                ((C 2).fair_of_noenvy (hDu.trans ((C 2).singleton_le (by simp))))
                ((C 2).fair_of_noenvy (hDv.trans ((C 2).singleton_le (by simp))))
            · exact ⟨1, 0, by omega, by simp, by simp⟩
            · exact ⟨0, 1, by omega, by simp, by simp⟩
          · exact isolated_large_D C hs h0 h1 h2 hba hab hD0hi hD1
              ((le_of_not_ge hDv).trans hDu) (le_of_not_ge hDv)
        · by_cases huv : C 2 {v} ≤ C 2 {u}
          · exact isolated_large_D C hs h0 h1 h2 hba hab hD0hi hD1 huv
              (huv.trans (le_of_not_ge hDu))
          · exact isolated_large_D C (separated_swap_uv hs) h0 h1 (topTwo_symm h2)
              hba hab hD0hi hD1 (le_of_not_ge huv) (le_of_not_ge hDu)
    · apply isolated_exchange C hs h0 h1 h2 hhiA hhi hab
      exact (hab.trans ((C 1).singleton_le (by simp : b ∈ ({b, v} : Finset α)))).trans
        (le_of_not_ge hU)

lemma isolated_oriented (C : Fin 3 → Cost α) {M R : Finset α} {a b u v : α}
    (hs : Separated M a b u v R)
    (hc : ∀ x ∈ M, x = a ∨ x = b ∨ x = u ∨ x = v ∨ x ∈ R)
    (h0 : TopTwo (C 0) M a b) (h1 : TopTwo (C 1) M a b)
    (h2 : TopTwo (C 2) M u v) (hba : C 0 {b} ≤ C 0 {a}) : Seed C M := by
  by_cases hsmall : C 0 {b} ≤ 2 * C 0 {u}
  · have hse : Separated M a b u v ∅ := separated_subset hs (empty_subset _)
    apply isolated_initial C hse h0 h1 h2 hba (by simpa using hsmall)
    · simpa only [insert_empty_eq] using
        ((h1.2.2.2 u hs.1.2.2.1 hs.2.1.2.1.symm hs.2.1.2.2.2.1.symm).2.trans
          ((C 1).singleton_le (by simp : b ∈ ({b, v} : Finset α))))
    · simpa only [insert_empty_eq] using
        ((h1.2.2.2 u hs.1.2.2.1 hs.2.1.2.1.symm hs.2.1.2.2.2.1.symm).1.trans
          ((C 1).le_double {a}))
  · have hsmall' : 2 * C 0 {u} < C 0 {b} := lt_of_not_ge hsmall
    by_cases hbig : C 0 {b} ≤ C 0 (insert u R)
    · have hstrict : C 0 {u} < C 0 {b} := by have := (C 0).nonneg {u}; linarith
      obtain ⟨D, hd, hlo, hhi⟩ := threshold_subset (C 0) R u (C 0 {b}) hstrict hbig (by
        intro x hx
        apply topTwo_outside h0 (hs.1.2.2.2.2 hx)
        · intro he; subst x; exact hs.2.2.1 hx
        · intro he; subst x; exact hs.2.2.2.1 hx)
      exact isolated_threshold C (separated_subset hs hd) h0 h1 h2 hba hsmall' hlo hhi
    · have hUb : C 0 (insert u R) ≤ C 0 {b} := le_of_not_ge hbig
      have hUa := hUb.trans hba
      by_cases hab : C 1 {a} ≤ C 1 {b}
      · exact seed_of_complete (isolated_full C hs hc h0 h1 hUa hUb hab)
      · have hba1 : C 1 {b} ≤ C 1 {a} := le_of_not_ge hab
        have hc' : ∀ x ∈ M, x = b ∨ x = a ∨ x = u ∨ x = v ∨ x ∈ R := by
          intro x hx
          rcases hc x hx with h | h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
        exact seed_of_complete (isolated_full C (separated_swap_ab hs) hc'
          (topTwo_symm h0) (topTwo_symm h1) hUb hUa hba1)

lemma seed_isolated (C : Fin 3 → Cost α) {M : Finset α} {a b u v : α}
    (h0 : TopTwo (C 0) M a b) (h1 : TopTwo (C 1) M a b)
    (h2 : TopTwo (C 2) M u v) (hd : Disjoint ({a, b} : Finset α) {u, v}) : Seed C M := by
  let R := M \ {a, b, u, v}
  have hn : a ≠ u ∧ a ≠ v ∧ b ≠ u ∧ b ≠ v := by
    have h := disjoint_left.mp hd
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro he
    · exact h (by simp : a ∈ ({a, b} : Finset α)) (by simp [he])
    · exact h (by simp : a ∈ ({a, b} : Finset α)) (by simp [he])
    · exact h (by simp : b ∈ ({a, b} : Finset α)) (by simp [he])
    · exact h (by simp : b ∈ ({a, b} : Finset α)) (by simp [he])
  have hs : Separated M a b u v R := by
    refine ⟨⟨h0.1, h0.2.1, h2.1, h2.2.1, sdiff_subset⟩,
      ⟨h0.2.2.1, hn.1, hn.2.1, hn.2.2.1, hn.2.2.2, h2.2.2.1⟩, ?_⟩
    simp [R]
  have hc : ∀ x ∈ M, x = a ∨ x = b ∨ x = u ∨ x = v ∨ x ∈ R := by
    intro x hx
    by_cases h : x ∈ ({a, b, u, v} : Finset α)
    · have hh : x = a ∨ x = b ∨ x = u ∨ x = v := by simpa using h
      tauto
    · exact Or.inr (Or.inr (Or.inr (Or.inr (mem_sdiff.mpr ⟨hx, h⟩))))
  by_cases hba : C 0 {b} ≤ C 0 {a}
  · exact isolated_oriented C hs hc h0 h1 h2 hba
  · have hc' : ∀ x ∈ M, x = b ∨ x = a ∨ x = u ∨ x = v ∨ x ∈ R := by
      intro x hx
      have hh := hc x hx
      tauto
    exact isolated_oriented C (separated_swap_ab hs) hc' (topTwo_symm h0)
      (topTwo_symm h1) h2 (le_of_not_ge hba)

lemma seed_disjoint (C : Fin 3 → Cost α) {M : Finset α} {a b c d p q : α}
    (h0 : TopTwo (C 0) M a b) (h1 : TopTwo (C 1) M c d)
    (h2 : TopTwo (C 2) M p q)
    (h01 : Disjoint ({a, b} : Finset α) {c, d})
    (h02 : Disjoint ({a, b} : Finset α) {p, q})
    (h12 : Disjoint ({c, d} : Finset α) {p, q}) : Seed C M := by
  have had : a ≠ d := disjoint_iff_ne.mp h01 a (by simp) d (by simp)
  have hac : a ≠ c := disjoint_iff_ne.mp h01 a (by simp) c (by simp)
  have hbc : b ≠ c := disjoint_iff_ne.mp h01 b (by simp) c (by simp)
  have hbd : b ≠ d := disjoint_iff_ne.mp h01 b (by simp) d (by simp)
  have hap : a ≠ p := disjoint_iff_ne.mp h02 a (by simp) p (by simp)
  have haq : a ≠ q := disjoint_iff_ne.mp h02 a (by simp) q (by simp)
  have hbp : b ≠ p := disjoint_iff_ne.mp h02 b (by simp) p (by simp)
  have hbq : b ≠ q := disjoint_iff_ne.mp h02 b (by simp) q (by simp)
  have hcp : c ≠ p := disjoint_iff_ne.mp h12 c (by simp) p (by simp)
  have hcq : c ≠ q := disjoint_iff_ne.mp h12 c (by simp) q (by simp)
  have hdp : d ≠ p := disjoint_iff_ne.mp h12 d (by simp) p (by simp)
  have hdq : d ≠ q := disjoint_iff_ne.mp h12 d (by simp) q (by simp)
  have hAM : ({c, q} : Finset α) ⊆ M := by simp [insert_subset_iff, h1.1, h2.2.1]
  have hBM : ({p, b} : Finset α) ⊆ M := by simp [insert_subset_iff, h2.1, h0.2.1]
  have hDM : ({a, d} : Finset α) ⊆ M := by simp [insert_subset_iff, h0.1, h1.2.1]
  refine ⟨![{c, q}, {p, b}, {a, d}], ?_, ?_, ?_⟩
  · apply partial_three M _ _ _ hAM hBM hDM
    · simp [hcp.symm, h2.2.2.1, hbc, hbq]
    · simp [hac, haq, h1.2.2.1.symm, hdq]
    · simp [hap, h0.2.2.1, hdp, hbd.symm]
  · have haA : a ∉ ({c, q} : Finset α) := by simp [hac, haq]
    have hbA : b ∉ ({c, q} : Finset α) := by simp [hbc, hbq]
    have hcB : c ∉ ({p, b} : Finset α) := by simp [hcp, hbc.symm]
    have hdB : d ∉ ({p, b} : Finset α) := by simp [hdp, hbd.symm]
    have hpD : p ∉ ({a, d} : Finset α) := by simp [hap.symm, hdp.symm]
    have hqD : q ∉ ({a, d} : Finset α) := by simp [haq.symm, hdq.symm]
    exact fair_three C {c, q} {p, b} {a, d}
      (topTwo_fair h0 hAM card_le_two haA hbA (Or.inr (by simp)))
      (topTwo_fair h0 hAM card_le_two haA hbA (Or.inl (by simp)))
      (topTwo_fair h1 hBM card_le_two hcB hdB (Or.inl (by simp)))
      (topTwo_fair h1 hBM card_le_two hcB hdB (Or.inr (by simp)))
      (topTwo_fair h2 hDM card_le_two hpD hqD (Or.inr (by simp)))
      (topTwo_fair h2 hDM card_le_two hpD hqD (Or.inl (by simp)))
  · intro i
    fin_cases i
    · exact topTwo_dominates h0 (j := 2) (k := 1) (by omega) (by simp) (by simp)
    · exact topTwo_dominates h1 (j := 0) (k := 2) (by omega) (by simp) (by simp)
    · exact topTwo_dominates h2 (j := 1) (k := 0) (by omega) (by simp) (by simp)

lemma perm_first_two (i j : Fin 3) (hij : i ≠ j) :
    ∃ e : Equiv.Perm (Fin 3), e 0 = i ∧ e 1 = j := by
  let f : Fin 2 → Fin 3 := ![0, 1]
  let g : Fin 2 → Fin 3 := ![i, j]
  have hf : Function.Injective f := by
    intro x y he
    fin_cases x <;> fin_cases y <;> simp [f] at *
  have hg : Function.Injective g := by
    intro x y he
    fin_cases x <;> fin_cases y <;> simp [g, hij, hij.symm] at *
  obtain ⟨e, he⟩ := Equiv.Perm.exists_extending_pair f g hf hg
  exact ⟨e, he 0, he 1⟩

lemma seed_shared_any (C : Fin 3 → Cost α) {M : Finset α}
    (tops : ∀ i, ∃ a b, TopTwo (C i) M a b)
    {i j : Fin 3} (hij : i ≠ j) {a b c : α}
    (hi : TopTwo (C i) M a b) (hj : TopTwo (C j) M a c) (hbc : b ≠ c) : Seed C M := by
  obtain ⟨e, he0, he1⟩ := perm_first_two i j hij
  obtain ⟨p, q, hpq⟩ := tops (e 2)
  apply seed_reindex e
  exact seed_shared (fun k => C (e k)) (by simpa [he0] using hi)
    (by simpa [he1] using hj) hpq hbc

lemma seed_intersecting (C : Fin 3 → Cost α) {M : Finset α} {a b c d p q : α}
    (h0 : TopTwo (C 0) M a b) (h1 : TopTwo (C 1) M c d)
    (h2 : TopTwo (C 2) M p q)
    (hint : ¬Disjoint ({a, b} : Finset α) {c, d}) : Seed C M := by
  obtain ⟨x, hx0, hx1⟩ := not_disjoint_iff.mp hint
  obtain ⟨y, hy⟩ := topTwo_reorient h0 hx0
  obtain ⟨z, hz⟩ := topTwo_reorient h1 hx1
  by_cases hyz : y = z
  · subst z
    by_cases hd : Disjoint ({x, y} : Finset α) {p, q}
    · exact seed_isolated C hy hz h2 hd
    · obtain ⟨w, hw0, hw2⟩ := not_disjoint_iff.mp hd
      obtain ⟨t, ht, h1'⟩ := topTwo_reorient_both hy hz hw0
      obtain ⟨s, hs⟩ := topTwo_reorient h2 hw2
      by_cases hts : t = s
      · subst s
        apply seed_common C (a := w) (b := t)
        intro i
        fin_cases i
        · exact ht
        · exact h1'
        · exact hs
      · have tops : ∀ i, ∃ a b, TopTwo (C i) M a b := by
          intro i
          fin_cases i
          · exact ⟨a, b, h0⟩
          · exact ⟨c, d, h1⟩
          · exact ⟨p, q, h2⟩
        exact seed_shared_any C tops (i := 0) (j := 2) (by omega) ht hs hts
  · exact seed_shared C hy hz h2 hyz

def rotation : Equiv.Perm (Fin 3) where
  toFun := ![1, 2, 0]
  invFun := ![2, 0, 1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

lemma seed_exists (C : Fin 3 → Cost α) (M : Finset α) : Seed C M := by
  by_cases hc : M.card ≤ 1
  · exact seed_small C M hc
  · have hc' : 2 ≤ M.card := by omega
    obtain ⟨a, b, h0⟩ := exists_topTwo (C 0) M hc'
    obtain ⟨c, d, h1⟩ := exists_topTwo (C 1) M hc'
    obtain ⟨p, q, h2⟩ := exists_topTwo (C 2) M hc'
    by_cases h01 : Disjoint ({a, b} : Finset α) {c, d}
    · by_cases h02 : Disjoint ({a, b} : Finset α) {p, q}
      · by_cases h12 : Disjoint ({c, d} : Finset α) {p, q}
        · exact seed_disjoint C h0 h1 h2 h01 h02 h12
        · apply seed_reindex rotation
          exact seed_intersecting (fun i => C (rotation i)) h1 h2 h0 h12
      · apply seed_reindex (Equiv.swap (1 : Fin 3) 2)
        apply seed_intersecting (fun i => C (Equiv.swap (1 : Fin 3) 2 i))
          (a := a) (b := b) (c := p) (d := q) (p := c) (q := d)
        · simpa [Equiv.swap_apply_def] using h0
        · simpa using h2
        · simpa using h1
        · exact h02
    · exact seed_intersecting C h0 h1 h2 h01

lemma cycle_three (b : Fin 3 → Fin 3) (hb : ∀ i, b i ≠ i) :
    ∃ e : Equiv.Perm (Fin 3), ∃ i, e i ≠ i ∧ ∀ j, e j = j ∨ e j = b j := by
  have h0 := hb 0
  have h1 := hb 1
  have h2 := hb 2
  by_cases h01 : b 0 = 1
  · by_cases h10 : b 1 = 0
    · refine ⟨Equiv.swap 0 1, 0, by simp, ?_⟩
      intro j
      fin_cases j <;> simp [Equiv.swap_apply_def, h01, h10]
    · have h12 : b 1 = 2 := by omega
      by_cases h21 : b 2 = 1
      · refine ⟨Equiv.swap 1 2, 1, by simp, ?_⟩
        intro j
        fin_cases j <;> simp [Equiv.swap_apply_def, h12, h21]
      · have h20 : b 2 = 0 := by omega
        refine ⟨rotation, 0, by change (1 : Fin 3) ≠ 0; omega, ?_⟩
        intro j
        fin_cases j <;> simp [rotation, h01, h12, h20]
  · have h02 : b 0 = 2 := by omega
    by_cases h20 : b 2 = 0
    · refine ⟨Equiv.swap 0 2, 0, by simp, ?_⟩
      intro j
      fin_cases j <;> simp [Equiv.swap_apply_def, h02, h20]
    · have h21 : b 2 = 1 := by omega
      by_cases h12 : b 1 = 2
      · refine ⟨Equiv.swap 1 2, 1, by simp, ?_⟩
        intro j
        fin_cases j <;> simp [Equiv.swap_apply_def, h12, h21]
      · have h10 : b 1 = 0 := by omega
        refine ⟨rotation.symm, 0, by change (2 : Fin 3) ≠ 0; omega, ?_⟩
        intro j
        fin_cases j <;> simp [rotation, h02, h10, h21]

def Sink (C : Fin 3 → Cost α) (X : Bundles α) (i : Fin 3) : Prop :=
  ∀ j, C i (X i) ≤ C i (X j)

def Remaining (M : Finset α) (X : Bundles α) : Finset α :=
  M.filter (Unallocated X)

omit [DecidableEq α] in
lemma unallocated_permute (X : Bundles α) (e : Equiv.Perm (Fin 3)) (b : α) :
    Unallocated (fun i => X (e i)) b ↔ Unallocated X b := by
  constructor
  · intro h i
    simpa only [e.apply_symm_apply] using h (e.symm i)
  · intro h i
    exact h (e i)

lemma remaining_permute (M : Finset α) (X : Bundles α) (e : Equiv.Perm (Fin 3)) :
    Remaining M (fun i => X (e i)) = Remaining M X := by
  ext b
  simp only [Remaining, mem_filter, unallocated_permute]

omit [DecidableEq α] in
lemma partial_permute {M : Finset α} {X : Bundles α} (h : Partial M X)
    (e : Equiv.Perm (Fin 3)) : Partial M (fun i => X (e i)) := by
  exact ⟨fun i => h.1 _, fun i j hij => h.2 _ _ (fun he => hij (e.injective he))⟩

lemma dominated_permute {f : Cost α} {M : Finset α} {X : Bundles α}
    (h : Dominated f M X) (e : Equiv.Perm (Fin 3)) : Dominated f M (fun i => X (e i)) := by
  obtain ⟨j, k, hjk, hh⟩ := h
  refine ⟨e.symm j, e.symm k, fun he => hjk (e.symm.injective he), ?_⟩
  intro b hb hu
  simpa only [e.apply_symm_apply] using hh b hb ((unallocated_permute X e b).mp hu)

lemma fair_cycle {C : Fin 3 → Cost α} {X : Bundles α} (h : Fair C X)
    (e : Equiv.Perm (Fin 3)) (he : ∀ i, e i = i ∨ ∀ j, C i (X (e i)) ≤ C i (X j)) :
    Fair C (fun i => X (e i)) := by
  intro i j
  rcases he i with hi | hi
  · simpa only [hi] using h i (e j)
  · exact (C i).fair_of_noenvy (hi (e j))

lemma prepare_sink {C : Fin 3 → Cost α} {M : Finset α} {X : Bundles α}
    (hp : Partial M X) (hf : Fair C X) (hd : ∀ i, Dominated (C i) M X) :
    ∃ Y, Partial M Y ∧ Fair C Y ∧ (∀ i, Dominated (C i) M Y) ∧
      Remaining M Y = Remaining M X ∧ ∃ s, Sink C Y s := by
  classical
  by_cases hs : ∃ s, Sink C X s
  · exact ⟨X, hp, hf, hd, rfl, hs⟩
  · have hmin : ∀ i, ∃ j : Fin 3, ∀ k, C i (X j) ≤ C i (X k) := by
      intro i
      obtain ⟨j, _, hj⟩ := exists_min_image (univ : Finset (Fin 3)) (fun j => C i (X j))
        ⟨0, mem_univ _⟩
      exact ⟨j, fun k => hj k (mem_univ _)⟩
    choose b hb using hmin
    have hne : ∀ i, b i ≠ i := by
      intro i he
      exact hs ⟨i, by simpa only [he, Sink] using hb i⟩
    obtain ⟨e, s, hs', he⟩ := cycle_three b hne
    refine ⟨fun i => X (e i), partial_permute hp e, ?_,
      fun i => dominated_permute (hd i) e, remaining_permute M X e, s, ?_⟩
    · apply fair_cycle hf e
      intro i
      rcases he i with hi | hi
      · exact Or.inl hi
      · exact Or.inr (by simpa only [hi] using hb i)
    · have hes : e s = b s := (he s).resolve_left hs'
      intro j
      simpa only [hes] using hb s (e j)

lemma dominated_mono {f : Cost α} {M : Finset α} {X Y : Bundles α}
    (h : Dominated f M X) (hs : ∀ i, X i ⊆ Y i) : Dominated f M Y := by
  obtain ⟨j, k, hjk, hh⟩ := h
  refine ⟨j, k, hjk, ?_⟩
  intro b hb hu
  have hu' : Unallocated X b := fun i hi => hu i (hs i hi)
  have hbound := hh b hb hu'
  exact ⟨hbound.1.trans (f.mono (hs j)), hbound.2.trans (f.mono (hs k))⟩

lemma remaining_mono {M : Finset α} {X Y : Bundles α} (hs : ∀ i, X i ⊆ Y i) :
    Remaining M Y ⊆ Remaining M X := by
  intro b hb
  obtain ⟨hm, hu⟩ := mem_filter.mp hb
  exact mem_filter.mpr ⟨hm, fun i hi => hu i (hs i hi)⟩

lemma dominated_sink {C : Fin 3 → Cost α} {M : Finset α} {X : Bundles α}
    {s j : Fin 3} (hs : Sink C X s) (hd : Dominated (C s) M X)
    {b : α} (hb : b ∈ M) (hu : Unallocated X b) (hjs : j ≠ s) :
    C s {b} ≤ C s (X j) := by
  obtain ⟨r, t, hrt, h⟩ := hd
  have hh := h b hb hu
  by_cases hjr : j = r
  · simpa only [hjr] using hh.1
  · by_cases hjt : j = t
    · simpa only [hjt] using hh.2
    · have hst : s = r ∨ s = t := by omega
      rcases hst with hsr | hst
      · have hbound : C s {b} ≤ C s (X s) := by simpa only [hsr] using hh.1
        exact hbound.trans (hs j)
      · have hbound : C s {b} ≤ C s (X s) := by simpa only [hst] using hh.2
        exact hbound.trans (hs j)

lemma insert_at_sink {C : Fin 3 → Cost α} {M : Finset α} {X : Bundles α}
    (hp : Partial M X) (hf : Fair C X) (hd : ∀ i, Dominated (C i) M X)
    {s : Fin 3} (hs : Sink C X s) {b : α} (hb : b ∈ Remaining M X) :
    ∃ Y, Partial M Y ∧ Fair C Y ∧ (∀ i, Dominated (C i) M Y) ∧
      Remaining M Y ⊂ Remaining M X := by
  obtain ⟨hbm, hbu⟩ := mem_filter.mp hb
  let Y := Function.update X s (insert b (X s))
  have hYs : Y s = insert b (X s) := Function.update_self _ _ _
  have hYn : ∀ i, i ≠ s → Y i = X i := fun i hi => Function.update_of_ne hi _ _
  have hXY : ∀ i, X i ⊆ Y i := by
    intro i
    by_cases hi : i = s
    · subst i
      rw [hYs]
      exact subset_insert _ _
    · rw [hYn i hi]
  refine ⟨Y, ?_, ?_, fun i => dominated_mono (hd i) hXY, ?_⟩
  · constructor
    · intro i
      by_cases hi : i = s
      · subst i
        rw [hYs]
        exact insert_subset hbm (hp.1 s)
      · rw [hYn i hi]
        exact hp.1 i
    · intro i j hij
      by_cases hi : i = s
      · subst i
        rw [hYs, hYn j hij.symm, disjoint_insert_left]
        exact ⟨hbu j, hp.2 _ _ hij⟩
      · by_cases hj : j = s
        · subst j
          rw [hYn i hi, hYs, disjoint_insert_right]
          exact ⟨hbu i, hp.2 _ _ hij⟩
        · rw [hYn i hi, hYn j hj]
          exact hp.2 _ _ hij
  · intro i j
    by_cases hi : i = s
    · subst i
      by_cases hj : j = s
      · subst j
        exact (C s).fair_self _
      · rw [hYs, hYn j hj]
        apply (C s).fair_of_le
        have hbound := dominated_sink hs (hd s) hbm hbu hj
        have hsmall := hs j
        have hsub := (C s).insert_le b (X s)
        linarith
    · rw [hYn i hi]
      exact (C i).fair_mono_right (hf i j) (hXY j)
  · apply ssubset_iff_subset_ne.mpr
    refine ⟨remaining_mono hXY, ?_⟩
    intro he
    have hby : b ∈ Remaining M Y := he.symm ▸ hb
    have hu := (mem_filter.mp hby).2
    apply hu s
    rw [hYs]
    exact mem_insert_self _ _

lemma complete_from_seed {C : Fin 3 → Cost α} {M : Finset α} (h : Seed C M) : Complete C M := by
  have go : ∀ n : ℕ, ∀ X : Bundles α, Partial M X → Fair C X →
      (∀ i, Dominated (C i) M X) → (Remaining M X).card = n → Complete C M := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro X hp hf hd hn
      rcases (Remaining M X).eq_empty_or_nonempty with he | ⟨b, hb⟩
      · refine ⟨X, hp, ?_, hf⟩
        intro x hx
        by_contra hall
        have hu : Unallocated X x := by simpa only [not_exists, Unallocated] using hall
        have hin : x ∈ Remaining M X := mem_filter.mpr ⟨hx, hu⟩
        simp only [he, notMem_empty] at hin
      · obtain ⟨Y, hyp, hyf, hyd, hyrem, s, hys⟩ := prepare_sink hp hf hd
        have hby : b ∈ Remaining M Y := hyrem.symm ▸ hb
        obtain ⟨Z, hzp, hzf, hzd, hzr⟩ := insert_at_sink hyp hyf hyd hys hby
        have hlt : (Remaining M Z).card < n := by
          rw [← hn, ← hyrem]
          exact card_lt_card hzr
        exact ih _ hlt Z hzp hzf hzd rfl
  obtain ⟨X, hp, hf, hd⟩ := h
  exact go _ X hp hf hd rfl

end AllocationProof

@[expose] public section

/-- For three agents with nonnegative, monotone and subadditive costs `C i` on the chores
`Fin m`, there is a partition `X` of the chores that is `2`-EFX: removing any chore from an
agent's bundle leaves a cost at most twice that agent's cost for any other bundle. -/
theorem exists_allocation_twoEFX_three_agents
    (m : ℕ) (C : Fin 3 → Finset (Fin m) → ℝ)
    (cost_nonnegative : ∀ i S, 0 ≤ C i S)
    (cost_monotone : ∀ i, Monotone (C i))
    (cost_subadditive : ∀ i S T, Disjoint S T → C i (S ∪ T) ≤ C i S + C i T) :
    ∃ X : Fin 3 → Finset (Fin m),
      (∀ i j, i ≠ j → Disjoint (X i) (X j)) ∧
      (∀ c : Fin m, ∃ i : Fin 3, c ∈ X i) ∧
      (∀ i j c, c ∈ X i → C i ((X i).erase c) ≤ 2 * C i (X j)) := by
  let costs : Fin 3 → AllocationProof.Cost (Fin m) := fun i =>
    ⟨C i, cost_nonnegative i, cost_monotone i, cost_subadditive i⟩
  obtain ⟨X, hp, hc, hf⟩ := AllocationProof.complete_from_seed
    (AllocationProof.seed_exists costs (univ : Finset (Fin m)))
  exact ⟨X, hp.2, fun c => hc c (mem_univ c), hf⟩

end
