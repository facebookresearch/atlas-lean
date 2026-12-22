/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

/-!
# Erasure price for distinct representatives in time windows

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
Foundations and Trends in Theoretical Computer Science 7 (2012), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan treats corruption at indexed word positions. The assignment
window and the interval-local price for erasures are local.
-/

@[expose] public section

namespace MathlibExt.InformationTheory.WindowAssignmentErasurePrice
open Finset

/-- **Assign distinct surviving time slots to named reports.**
Report $i$ may use any integer tick in its closed window $[l_i,h_i]$. No erased tick
may be used, and two reports cannot use the same tick. The assignment is chosen after
the erased set is revealed. The reports need not have distinct endpoints or lengths.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
Foundations and Trends in Theoretical Computer Science 7 (2012), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan discusses worst-case damage to indexed symbols. This
ordered-slot recovery model is defined here. -/
def recover {I : Type*} (l h : I → ℕ) (E : Finset ℕ) :=
  ∃ f : I → ℕ,Function.Injective f ∧ ∀ i, f i∈Icc (l i) (h i) \ E

private theorem hall {I : Type*} [Fintype I] (l h : I → ℕ) (proper : ∀ i, l i ≤ h i) (E :
    Finset ℕ) :
    recover l h E ↔ ∀ a b, a≤b →
      (univ.filter (fun i ↦ a≤l i ∧ h i≤b)).card≤(Icc a b \ E).card := by
  classical
  constructor
  · rintro ⟨f,inj,ok⟩ a b _
    apply card_le_card_of_injOn f _ inj.injOn; intro i m
    obtain ⟨lo,hi⟩ := (mem_filter.mp m).2; obtain ⟨win,live⟩ := mem_sdiff.mp (ok i)
    exact mem_sdiff.mpr ⟨mem_Icc.mpr ⟨lo.trans (mem_Icc.mp win).1,(mem_Icc.mp win).2.trans hi⟩,live⟩
  · intro tests; apply (all_card_le_biUnion_card_iff_existsInjective' _).1
    intro S; induction S using Finset.strongInductionOn
    rename_i S ih
    by_cases ne : S.Nonempty
    · let W := fun i ↦ Icc (l i) (h i); let U := S.biUnion W
      have live (A : Finset I) : A.biUnion (fun i ↦ W i \ E) = A.biUnion W \ E := by
        ext k; simp [mem_biUnion]; tauto
      change S.card≤(S.biUnion (fun i ↦ W i \ E)).card; rw [live]
      obtain ⟨i,hi⟩ := ne; have cell (j) (hj : j∈S) : W j⊆U := fun k hk ↦ mem_biUnion.mpr ⟨j,hj,hk⟩
      have low (j) : l j∈W j := mem_Icc.mpr ⟨le_rfl,proper j⟩
      have high (j) : h j∈W j := mem_Icc.mpr ⟨proper j,le_rfl⟩
      have u : U.Nonempty := ⟨_,cell i hi (low i)⟩; let a := U.min' u; let b := U.max' u
      have ma := U.min'_mem u; have mb := U.max'_mem u; change a∈U at ma; change b∈U at mb
      have ab : a≤b := U.min'_le _ mb
      by_cases full : Icc a b ⊆ U
      · have sub : S⊆univ.filter (fun i ↦ a≤l i ∧ h i≤b) := fun j hj ↦ mem_filter.mpr
          ⟨mem_univ _,U.min'_le _ (cell j hj (low j)),U.le_max' _ (cell j hj (high j))⟩
        exact (card_le_card sub).trans ((tests a b ab).trans (card_le_card
            (Finset.sdiff_subset_sdiff_left E full)))
      · obtain ⟨k,inside,out⟩ := not_subset.mp full
        have ak := (mem_Icc.mp inside).1; have kb := (mem_Icc.mp inside).2
        have gap (j) (hj : j∈S) : h j<k ∨ k<l j := by
          by_contra! z; exact out (cell j hj (mem_Icc.mpr ⟨z.2,z.1⟩))
        let L := S.filter (fun i ↦ h i<k); let R := S.filter (fun i ↦ ¬h i<k)
        obtain ⟨il,ilS,al⟩ := mem_biUnion.mp ma; obtain ⟨ir,irS,br⟩ := mem_biUnion.mp mb
        have vl : h il<k := (gap il ilS).resolve_right (not_lt.mpr (le_trans (mem_Icc.mp al).1 ak))
        have vr : ¬h ir<k := not_lt.mpr (kb.trans (mem_Icc.mp br).2)
        have less {f : I → Prop} [DecidablePred f] (j) (v : j∈S) (no : ¬f j) : S.filter f ⊂ S :=
          Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _,fun eq ↦ no ((mem_filter.mp (eq ▸
              v)).2)⟩
        have left := ih L (less ir irS vr); have right := ih R (less il ilS (not_not.mpr vl))
        let V := fun A : Finset I ↦ A.biUnion (fun i ↦ W i \ E)
        have dis : Disjoint (V L) (V R) := by
          apply disjoint_left.mpr; intro z zl zr
          obtain ⟨j,mj,hj⟩ := mem_biUnion.mp zl; obtain ⟨i,mi,hi⟩ := mem_biUnion.mp zr
          have t := (gap i (mem_filter.mp mi).1).resolve_left (mem_filter.mp mi).2
          have p := (mem_Icc.mp (mem_sdiff.mp hi).1).1; have q := (mem_Icc.mp (mem_sdiff.mp hj).1).2
          have r := (mem_filter.mp mj).2; omega
        have sub : V L∪V R⊆U\E := by
          intro t ht; rcases mem_union.mp ht with h|h <;> obtain ⟨j,m,v⟩ := mem_biUnion.mp h <;>
            exact mem_sdiff.mpr ⟨cell j (mem_filter.mp m).1 (mem_sdiff.mp v).1,(mem_sdiff.mp v).2⟩
        have cap := card_le_card sub; rw [card_union_of_disjoint dis] at cap
        have count := card_filter_add_card_filter_not (s := S) (fun i ↦ h i<k)
        change L.card+R.card=S.card at count; change L.card≤(V L).card at left
        change R.card≤(V R).card at right; change S.card≤(U\E).card; omega
    · rw [not_nonempty_iff_eq_empty.mp ne]; simp

/-- **The exact erasure price of an ordered assignment is witnessed inside one interval.**
Assume finitely many named reports have nonempty time windows and have a simultaneous
assignment before any erasure. Every tick has a nonnegative deletion cost. An adversary must
    leave at least two
surviving choices in every individual window. Global assignment failure is affordable
exactly when some interval contains at least three whole windows and one can buy,
without violating that two-choice protection, a subset of its ticks of
size exactly its original slack plus one. Here slack is its number of ticks minus the
number of report windows wholly inside it. No deletion outside that interval is needed,
even if the unions of all damaged windows and all affordable ticks are disconnected.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
Foundations and Trends in Theoretical Computer Science 7 (2012), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan discusses worst-case corruption of indexed positions. The
local price certificate for loss of distinct representatives is proved here. -/
theorem obstruction {I : Type*} [Fintype I] (l h : I → ℕ) (proper : ∀ i, l i ≤ h i)
    (initial : recover l h ∅) (c : ℕ → ℝ) (non : ∀ j, 0 ≤ c j) (b : ℝ) :
    let safe := fun E : Finset ℕ ↦ ∀ i,2≤(Icc (l i) (h i) \ E).card
    (∃ E : Finset ℕ, safe E ∧ (∑ j∈E,c j)≤b ∧ ¬recover l h E) ↔
      ∃ a z : ℕ, a≤z ∧ let W := Icc a z; let D := (univ.filter (fun i ↦ a≤l i ∧ h i≤z)).card
        3≤D ∧ ∃ T⊆W,safe T ∧ T.card=W.card-D+1 ∧ (∑ j∈T,c j)≤b := by
  classical
  intro safe
  constructor
  · rintro ⟨E,protect,price,fail⟩; rw [hall l h proper] at fail; push Not at fail
    obtain ⟨a,z,az,loss⟩ := fail
    let W := Icc a z; let d := (univ.filter (fun i ↦ a≤l i ∧ h i≤z)).card
    have old := (hall l h proper ∅).1 initial a z az; simp only [sdiff_empty] at old
    change d≤W.card at old; change (W\E).card<d at loss
    obtain ⟨i,hi⟩ := card_pos.mp (show 0<d by omega)
    obtain ⟨al,hz⟩ := (mem_filter.mp hi).2
    have live : 2≤(W\E).card := (protect i).trans (card_le_card (Finset.sdiff_subset_sdiff_left
        E (Icc_subset_Icc al hz)))
    have three : 3≤d := by omega
    rw [card_sdiff,inter_comm E W] at loss
    obtain ⟨T,sub,sz⟩ := exists_subset_card_eq (s := W∩E) (show W.card-d+1≤(W∩E).card by omega)
    refine ⟨a,z,az,three,T,sub.trans inter_subset_left,fun i ↦ (protect i).trans
      (card_le_card (Finset.sdiff_subset_sdiff_right _ (sub.trans inter_subset_right))),sz,?_⟩
    exact (sum_le_sum_of_subset_of_nonneg (sub.trans inter_subset_right) (fun j _ _ ↦ non
        j)).trans price
  · rintro ⟨a,z,az,pos,T,sub,protect,sz,price⟩; refine ⟨T,protect,price,fun fit ↦ ?_⟩
    have live := (hall l h proper T).1 fit a z az
    rw [card_sdiff,inter_eq_left.mpr sub] at live; omega

end MathlibExt.InformationTheory.WindowAssignmentErasurePrice
