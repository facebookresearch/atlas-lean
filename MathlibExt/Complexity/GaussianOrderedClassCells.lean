/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Real
open scoped BigOperators

/-- **Pairwise crossing points determine which labels win in an ordered Gaussian classifier.**
Use finitely many strictly increasing real centers, positive prior weights and common variance
$v>0$. The selected labels maximize prior weight times Gaussian density. A label wins exactly
above all crossings with smaller centers and below all crossings with larger ones, endpoints
included. It wins strictly somewhere precisely when each left crossing precedes each right
crossing. Across two distinct observations in increasing order, winning indices never decrease.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Notation 11.1, p. 328, gives the standard Gaussian density. The exact
decision cells for finitely many distinct ordered centers with positive prior weights and common
variance, including the criterion for a class to win on an open interval and the impossibility
of backwards switches, are proved here. -/
theorem gaussian_ordered_class_cells {n : ℕ} (u w : Fin n → ℝ) (centers : StrictMono u)
    (prior : ∀ i, 0 < w i) (v : ℝ) (var : 0 < v) :
    let f := fun (i : Fin n) x => w i*exp (-((x-u i)^2)/(2*v))
    let c := fun i j => (u i+u j)/2+v*(log (w i)-log (w j))/(u j-u i)
    let win := fun i x => ∀ j,f j x≤f i x
    let solo := fun i x => ∀ j,j≠i → f j x<f i x
    (∀ i x,win i x ↔ (∀ l,l < i → c l i≤x) ∧ ∀ j,i < j → x≤c i j) ∧
      (∀ i,(∃ x,solo i x) ↔ ∀ l j,l < i → i < j → c l i<c i j) ∧
      ∀ i j x y,x<y → win i x → win j y → i≤j := by
  classical
  intro f c win solo
  have diff i j x : log (f j x)-log (f i x)=(u j-u i)/v*(x-c i j) := by
    dsimp only [f,c]; rw [log_mul (prior _).ne' (exp_pos _).ne',
      log_mul (prior _).ne' (exp_pos _).ne',log_exp,log_exp]
    by_cases e : i=j
    · subst j; ring
    · have ne := sub_ne_zero.mpr (centers.injective.ne (Ne.symm e)); field_simp [var.ne',ne]; ring
  have cmp i j (ij : i < j) x : (f i x≤f j x ↔ c i j≤x) ∧ (f i x<f j x ↔ c i j<x) := by
    have p := mul_pos (prior i) (exp_pos (-((x-u i)^2)/(2*v)))
    have q := mul_pos (prior j) (exp_pos (-((x-u j)^2)/(2*v)))
    have slope := div_pos (sub_pos.mpr (centers ij)) var
    change 0<f i x at p; change 0<f j x at q
    rw [←log_le_log_iff p q,←log_lt_log_iff p q,←sub_nonneg,←sub_pos,diff,
      mul_nonneg_iff_of_pos_left slope,mul_pos_iff_of_pos_left slope,sub_nonneg,sub_pos]
    exact ⟨Iff.rfl,Iff.rfl⟩
  have both i x : win i x ↔ (∀ l,l < i → c l i≤x) ∧ ∀ j,i < j → x≤c i j := by
    constructor
    · intro h; exact ⟨fun l lt => (cmp l i lt x).1.mp (h l),fun j lt =>
        le_of_not_gt fun gt => (not_lt_of_ge (h j)) ((cmp i j lt x).2.mpr gt)⟩
    · rintro ⟨l,r⟩ j; rcases lt_trichotomy j i with lt|eq|gt
      · exact (cmp j i lt x).1.mpr (l j lt)
      · rw [eq]
      · exact le_of_not_gt fun hi => (r j gt).not_gt ((cmp i j gt x).2.mp hi)
  refine ⟨both,?_,?_⟩
  · intro i; constructor
    · rintro ⟨x,h⟩ l j li ij; apply ((cmp l i li x).2.mp (h l li.ne)).trans
      exact lt_of_not_ge fun le => (not_le_of_gt (h j ij.ne')) ((cmp i j ij x).1.mpr le)
    · intro sep
      let L := (univ.filter fun l => l < i).image (fun l => c l i)
      let R := (univ.filter fun j => i < j).image (fun j => c i j)
      have between : ∃ x : ℝ,(∀ v∈L,v<x) ∧ ∀ v∈R,x<v := by
        by_cases l : L.Nonempty
        · let a := L.max' l; have mx v (hv : v∈L) : v≤a := le_max' _ _ hv
          by_cases r : R.Nonempty
          · let b := R.min' r; have mab : a<b := by
              obtain ⟨s,hs,eq⟩ := mem_image.mp (max'_mem L l)
              obtain ⟨t,ht,eq'⟩ := mem_image.mp (min'_mem R r)
              change L.max' l<R.min' r; rw [←eq,←eq']
              exact sep s t (mem_filter.mp hs).2 (mem_filter.mp ht).2
            exact ⟨(a+b)/2,fun z hz => by linarith only [mx z hz,mab],
              fun z hz => by linarith only [min'_le R z hz,mab]⟩
          · exact ⟨a+1,fun z hz => by linarith only [mx z hz],fun z hz => (r ⟨z,hz⟩).elim⟩
        · by_cases r : R.Nonempty
          · exact ⟨R.min' r-1,fun z hz => (l ⟨z,hz⟩).elim,
              fun z hz => by linarith only [min'_le R z hz]⟩
          · exact ⟨0,fun z hz => (l ⟨z,hz⟩).elim,fun z hz => (r ⟨z,hz⟩).elim⟩
      obtain ⟨x,left,right⟩ := between; refine ⟨x,?_⟩
      intro j ne; rcases lt_or_gt_of_ne ne with lt|gt
      · exact (cmp j i lt x).2.mpr (left _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,lt⟩)))
      · exact lt_of_not_ge fun le =>
          (right _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,gt⟩))).not_ge
            ((cmp i j gt x).1.mp le)
  · intro i j x y xy hi hj; by_contra! lt
    exact xy.not_ge (((both j y).mp hj).2 i lt |>.trans (((both i x).mp hi).1 j lt))

end MathlibExt.Probability
