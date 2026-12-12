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

/-- **Nearest nested-event law and its maximum-mass chain recursion.**
A Boolean observation is a subset of a finite set of labels. A nested-event law lives
on a chain under inclusion. For a given probability mass function, the smallest total
variation distance to such laws equals one minus the greatest mass of a chain. On a
specified chain, equality with the off-chain mass requires exactly that every on-chain
atom keeps or gains mass. For nonempty $A$, the largest chain mass below $A$ equals the
mass of $A$ plus the best value after removing one label. No marginals of the repairing
law are prescribed.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.31(a), p. 239, includes sampling prefixes of an increasing
path in the Boolean cube. The nearest nested-event law for an arbitrary input distribution is
proved here. -/
theorem nested_event_variation {I : Type*} [Fintype I] [DecidableEq I] (p : Finset I → ℝ)
    (np : ∀ s, 0 ≤ p s) (sp : (∑ s, p s) = 1) :
    let chain := fun C : Finset (Finset I) => ∀ s∈C,∀ t∈C,s⊆t ∨ t⊆s
    let mass := fun C : Finset (Finset I) => ∑ s∈C,p s
    let tv := fun q : Finset I → ℝ => (∑ s,|p s-q s|)/2
    let fits := fun (C : Finset (Finset I)) (q : Finset I → ℝ) =>
      (∀ s,0≤q s) ∧ (∑ s,q s)=1 ∧ ∀ s∉C,q s=0
    ∃ W : Finset I → ℝ,(∀ A, IsGreatest {m | ∃ C ⊆ A.powerset,chain C ∧ mass C=m} (W A)) ∧
      W ∅=p ∅ ∧ (∀ A (h : A.Nonempty), W A=p A+A.sup' h (fun i => W (A.erase i))) ∧
      IsLeast {v | ∃ C q,chain C ∧ fits C q ∧ tv q=v} (1-W univ) ∧
      ∀ C q,fits C q → 1-mass C≤tv q ∧ (tv q=1-mass C ↔ ∀ s∈C,p s≤q s) := by
  classical
  intro chain mass tv fits
  let F := fun A : Finset I => A.powerset.powerset.filter chain
  have empty A : ∅∈F A := by simp [F,chain]
  choose C mem best using fun A => exists_max_image (F A) mass ⟨_,empty A⟩
  let W := fun A => mass (C A)
  have valid A := mem_filter.mp (mem A)
  have sub A : C A⊆A.powerset := mem_powerset.mp (valid A).1
  have opt A D (inc : D⊆A.powerset) (ok : chain D) : mass D≤W A :=
    best A D (mem_filter.mpr ⟨mem_powerset.mpr inc,ok⟩)
  have addTop A D (inc : D⊆A.powerset) (ch : chain D) : chain (insert A D) := by
    intro s hs t ht
    rcases mem_insert.mp hs with e|hs
    · subst s; rcases mem_insert.mp ht with e|ht
      · exact Or.inl e.ge
      · exact Or.inr (mem_powerset.mp (inc ht))
    · rcases mem_insert.mp ht with e|ht
      · subst t; exact Or.inl (mem_powerset.mp (inc hs))
      · exact ch _ hs _ ht
  have onLaw D q (ok : fits D q) : 1-mass D≤tv q ∧ (tv q=1-mass D ↔ ∀ s∈D,p s≤q s) := by
    let gain := fun s => |p s-q s|-(q s-p s)
    have sg : (∑ s∈D,q s)=1 := by
      rw [←ok.2.1]; exact sum_subset (subset_univ _) (fun s _ h => ok.2.2 s h)
    have out : (∑ s∈Dᶜ,|p s-q s|)=∑ s∈Dᶜ,p s := sum_congr rfl fun i hi => by
      rw [ok.2.2 i (mem_compl.mp hi),sub_zero,abs_of_nonneg (np i)]
    have split := sum_add_sum_compl D p; rw [sp] at split
    have id : 2*(tv q-(1-mass D))=∑ s∈D,gain s := by
      dsimp only [tv,mass,gain]; rw [←sum_add_sum_compl D (fun s => |p s-q s|),out,
        sum_sub_distrib,sum_sub_distrib,sg]; linarith only [split]
    have nn s : 0≤gain s := by dsimp only [gain]; linarith only [neg_abs_le (p s-q s)]
    have eq s : gain s=0 ↔ p s≤q s := by
      dsimp only [gain]
      rw [sub_eq_zero,show q s-p s= -(p s-q s) by ring,abs_eq_neg_self,sub_nonpos]
    refine ⟨by linarith only [id,sum_nonneg (s := D) (fun s _ => nn s)],?_⟩
    constructor
    · intro same s hs; rw [same,sub_self,mul_zero] at id
      exact (eq s).mp ((sum_eq_zero_iff_of_nonneg (fun s _ => nn s)).mp id.symm s hs)
    · intro all; have zero := sum_eq_zero (s := D) (fun s hs => (eq s).mpr (all s hs))
      linarith only [id,zero]
  refine ⟨W,fun A => ⟨⟨C A,sub A,(valid A).2,rfl⟩,?_⟩,?_,?_,?_,onLaw⟩
  · rintro _ ⟨D,s,ch,rfl⟩; exact opt _ _ s ch
  · apply le_antisymm
    · apply (sum_le_sum_of_subset_of_nonneg (sub ∅) (fun i _ _ => np i)).trans_eq; simp
    · simpa [mass] using opt ∅ {∅} (by simp) (by simp [chain])
  · intro A h; let D := (C A).erase A
    have dc : chain D := fun i hi j hj => (valid A).2 i (mem_of_mem_erase hi) j (mem_of_mem_erase
      hj)
    have inc : ∃ i∈A,D⊆(A.erase i).powerset := by
      by_cases e : D.Nonempty
      · obtain ⟨s,hs,mx⟩ := exists_max_image D card e
        have proper : s⊂A := ssubset_of_subset_of_ne (mem_powerset.mp (sub A (mem_of_mem_erase
          hs))) (mem_erase.mp hs).1
        obtain ⟨i,hi,ni⟩ := exists_of_ssubset proper
        refine ⟨i,hi,fun t ht => mem_powerset.mpr ?_⟩
        have ts : t⊆s := (dc t ht s hs).elim id (fun st => (eq_of_subset_of_card_le st (mx _
          ht)).ge)
        exact ts.trans (subset_erase.mpr ⟨(mem_powerset.mp (sub A (mem_of_mem_erase hs))),ni⟩)
      · obtain ⟨i,hi⟩ := h; exact ⟨i,hi,by rw [not_nonempty_iff_eq_empty.mp e]; simp⟩
    obtain ⟨i,hi,si⟩ := inc
    have lb t (ht : t∈A) : p A+W (A.erase t)≤W A := by
      have ex : A∉C (A.erase t) := fun hc => (mem_erase.mp ((mem_powerset.mp (sub _ hc)) ht)).1 rfl
      have sA : C (A.erase t)⊆A.powerset := (sub _).trans (powerset_mono.mpr (erase_subset ..))
      have upper := opt A (insert A (C (A.erase t))) (insert_subset (mem_powerset.mpr Subset.rfl)
        sA)
        (addTop _ _ sA (valid _).2); simpa [mass,sum_insert ex,W] using upper
    apply le_antisymm
    · have le := (opt _ _ si dc).trans (le_sup' (fun j => W (A.erase j)) hi)
      by_cases hc : A∈C A
      · have eq := sum_erase_add (C A) p hc; change mass D+p A=W A at eq; linarith
      · have eq : D=C A := erase_eq_of_notMem hc; change mass D≤_ at le; rw [eq] at le
        exact le.trans (le_add_of_nonneg_left (np A))
    · obtain ⟨j,hj,eq⟩ := exists_mem_eq_sup' h (fun j => W (A.erase j)); rw [eq]; exact lb j hj
  · constructor
    · let B := insert univ (C univ)
      have ch := addTop univ (C univ) (sub _) (valid _).2
      have eq : mass B=W univ := le_antisymm (opt _ _ (by simp [B]) ch)
        (sum_le_sum_of_subset_of_nonneg (subset_insert _ _) (fun i _ _ => np i))
      let q := fun s => (if s∈B then p s else 0)+(if s=univ then 1-mass B else 0)
      have cap : mass B≤1 := (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => np
        i)).trans_eq sp
      have ok : fits B q := by
        refine ⟨fun i => add_nonneg (by split_ifs <;> first | exact np _ | rfl) (by split_ifs <;>
          linarith),?_,?_⟩
        · dsimp only [q]; rw [sum_add_distrib]; simp [mass]
        · intro s no; have ne : s≠univ := fun e => no (e ▸ mem_insert_self ..); simp [q,no,ne]
      refine ⟨B,q,ch,ok,?_⟩; rw [←eq]; apply (onLaw B q ok).2.mpr; intro s hs
      simp only [q,hs,ite_true]; split_ifs <;> linarith
    · rintro _ ⟨D,q,ch,ok,rfl⟩
      have b := opt univ D (by simp) ch; linarith only [b,(onLaw D q ok).1]

end MathlibExt.Probability
