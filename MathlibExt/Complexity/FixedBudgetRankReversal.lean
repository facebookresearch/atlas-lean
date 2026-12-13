/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset
open scoped BigOperators

private theorem rankUpperCut {I : Type*} (P A : Finset I) (w : I → ℝ) (sub : A ⊆ P) :
    (∀ B ⊆ P, B.card = A.card → ∑ i ∈ B, w i ≤ ∑ i ∈ A, w i) ↔
      ∀ i ∈ A, ∀ j ∈ P, j ∉ A → w j ≤ w i := by
  classical
  constructor
  · intro best i hi j hj out; have fresh : j∉A.erase i := fun h => out (mem_of_mem_erase h)
    have v := best (insert j (A.erase i)) (insert_subset hj ((erase_subset _ _).trans sub))
      (by rw [card_insert_of_notMem fresh,card_erase_of_mem hi]; have := card_pos.mpr ⟨i,hi⟩; omega)
    rw [sum_insert fresh,←sum_erase_add A w hi] at v; linarith only [v]
  · intro border B bp card
    have eq : (B\A).card=(A\B).card := card_sdiff_comm card
    have small : (∑ i∈B\A,w i)≤∑ i∈A\B,w i := by
      by_cases non : (A\B).Nonempty
      · obtain ⟨k,hk,minimal⟩ := exists_min_image (A\B) w non
        have low := sum_le_sum (s := B\A) (g := fun _ => w k) (fun j hj =>
          border k (mem_sdiff.mp hk).1 j (bp (mem_sdiff.mp hj).1) (mem_sdiff.mp hj).2)
        have hi := sum_le_sum (s := A\B) (f := fun _ => w k) (fun j hj => minimal j hj)
        simpa only [sum_const,eq] using low.trans (by simpa only [sum_const,eq] using hi)
      · have ae := not_nonempty_iff_eq_empty.mp non; rw [ae,card_empty,card_eq_zero] at eq
        rw [ae,eq]
    have a := sum_sdiff (f := w) (inter_subset_left : A∩B⊆A)
    have b := sum_sdiff (f := w) (inter_subset_right : A∩B⊆B)
    have xa : A\(A∩B)=A\B := by ext i; simp
    have xb : B\(A∩B)=B\A := by ext i; simp
    rw [xa] at a; rw [xb] at b; linarith only [small,a,b]

/-- **All worst fixed-budget label exchanges for a pair of rankers.**
On a finite cohort, compare two scores by their signed difference of case-control concordances; ties
give half credit. Move equally many labels in both directions. Among edits of that same size, a
proposed edit minimizes the concordance difference exactly if every removed case has at least the
full-cohort rank contrast of each retained case and every promoted control has at most the contrast
of each untouched control. Weak inequalities include all optimal choices at tied boundaries. The
concordance numerator suffices because all comparisons have the same case and control counts.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, sets up averaging functions over a finite
reference law. Worst-case changes in paired rank concordance under a fixed number of
prevalence-preserving label exchanges is proved here. -/
theorem fixed_budget_rank_reversal {I : Type*} [Fintype I] [DecidableEq I]
    (a b : I → ℝ) (P D U : Finset I) (dp : D ⊆ P) (up : U ⊆ univ \ P) (size : D.card = U.card) :
    let cmp := fun (f : I → ℝ) i j => if f j<f i then (1:ℝ) else if f i<f j then 0 else 1/2
    let g := fun i j => cmp a i j-cmp b i j; let w := fun i => ∑ j,g i j
    let A := fun Q : Finset I => ∑ i∈Q,∑ j∈univ\Q,g i j
    let edit := fun d u : Finset I => (P\d)∪u
    (edit D U).card=P.card ∧ ((∀ d⊆P,∀ u⊆univ\P,d.card=D.card → u.card=U.card →
      A (edit D U)≤A (edit d u)) ↔ (∀ i∈D,∀ j∈P,j∉D → w j≤w i) ∧
        (∀ i∈U,∀ j∈univ\P,j∉U → w i≤w j)) := by
  classical
  intro cmp g w A edit
  have swap f i j : cmp f i j+cmp f j i=1 := by
    rcases lt_trichotomy (f i) (f j) with lt|eq|gt
    · simp [cmp,lt,lt.not_gt]
    · simp [cmp,eq]; norm_num
    · simp [cmp,gt,gt.not_gt]
  have anti i j : g i j= -g j i := by dsimp only [g]; linarith only [swap a i j,swap b i j]
  have value Q : A Q=∑ i∈Q,w i := by
    have cancel : (∑ i∈Q,∑ j∈Q,g i j)=0 := by
      have e : (∑ i∈Q,∑ j∈Q,g i j)= -(∑ i∈Q,∑ j∈Q,g i j) := by
        conv_lhs => rw [sum_comm]
        simp_rw [←sum_neg_distrib]; apply sum_congr rfl; intro j _; apply sum_congr rfl
        intro i _; exact anti i j
      linarith only [e]
    have row i := sum_sdiff (f := g i) (subset_univ Q)
    dsimp only [A,w]; have eq := sum_congr (s₁ := Q) rfl (fun i _ => row i)
    rw [sum_add_distrib,cancel,add_zero] at eq; exact eq
  have dis d u (sub : u⊆univ\P) : Disjoint (P\d) u := disjoint_left.mpr
    (fun _ hp hu => (mem_sdiff.mp (sub hu)).2 (mem_sdiff.mp hp).1)
  have form d u (dsub : d⊆P) (usub : u⊆univ\P) : A (edit d u)=A P-(∑ i∈d,w i)+(∑ i∈u,w i) := by
    rw [value,value]; dsimp only [edit]; rw [sum_union (dis _ _ usub)]
    linarith only [sum_sdiff (f := w) dsub]
  refine ⟨?_,⟨?_,?_⟩⟩
  · dsimp only [edit]; rw [card_union_of_disjoint (dis _ _ up),card_sdiff_of_subset dp,←size]
    exact Nat.sub_add_cancel (card_le_card dp)
  · intro best; constructor
    · apply (rankUpperCut P D w dp).mp; intro d sub eq; have v := best d sub U up eq rfl
      rw [form _ _ dp up,form _ _ sub up] at v; linarith only [v]
    · have small : ∀ u⊆univ\P,u.card=U.card → (∑ i∈u,-w i)≤∑ i∈U,-w i := by
        intro u sub eq; have v := best D dp u sub rfl eq; rw [form _ _ dp up,form _ _ dp sub] at v
        simp only [sum_neg_distrib]; linarith only [v]
      simpa only [neg_le_neg_iff] using (rankUpperCut _ _ (fun i => -w i) up).mp small
  · rintro ⟨high,low⟩ d dsub u usub de ue
    have vd := (rankUpperCut _ _ _ dp).mpr high d dsub de
    have vu := (rankUpperCut _ _ (fun i => -w i) up).mpr
      (by simpa only [neg_le_neg_iff] using low) u usub ue
    simp only [sum_neg_distrib] at vu; rw [form _ _ dp up,form _ _ dsub usub]; linarith only [vd,vu]

end MathlibExt.Probability
