/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset
open scoped BigOperators

private lemma boxSum {I : Type*} (s : Finset I) (l u : I → ℝ)
    (ok : ∀ i ∈ s, l i ≤ u i) (t : ℝ) (lo : ∑ i ∈ s, l i ≤ t) (hi : t ≤ ∑ i ∈ s, u i) :
    ∃ z : I → ℝ, (∀ i ∈ s, z i ∈ Set.Icc (l i) (u i)) ∧ ∑ i ∈ s, z i = t := by
  let L := ∑ i ∈ s, l i; let U := ∑ i ∈ s, u i
  by_cases eq : U=L
  · exact ⟨l,fun i h => ⟨le_rfl,ok i h⟩,le_antisymm lo (show t≤L from hi.trans_eq eq)⟩
  have d : 0<U-L := sub_pos.mpr (lt_of_le_of_ne (sum_le_sum ok) (Ne.symm eq))
  let a := (t-L)/(U-L)
  have pa : 0≤a := div_nonneg (sub_nonneg.mpr lo) d.le
  have ha : a≤1 := (div_le_one d).mpr (sub_le_sub_right hi _)
  refine ⟨fun i => l i+a*(u i-l i),?_,?_⟩
  · intro i h; have q := sub_nonneg.mpr (ok i h)
    exact ⟨le_add_of_nonneg_right (mul_nonneg pa q),by
      nlinarith only [mul_nonneg (sub_nonneg.mpr ha) q]⟩
  · rw [sum_add_distrib,←mul_sum,sum_sub_distrib]; change L+a*(U-L)=t
    dsimp only [a]; rw [div_mul_cancel₀ _ d.ne']; ring

/-- **An event with prescribed row masses and first-column mass exists exactly within explicit
cell bounds.**
Give the masses $a_i,b_i$ of the two columns in each row, the row event totals $r_i$ and
first-column event total $t$. A row can contribute from $l_i=\max(0,r_i-b_i)$ to
$u_i=\min(a_i,r_i)$ in the first column. Provided each row total is feasible, a common
binary event allocation exists exactly for $\sum l_i\le t\le\sum u_i$. With that column
total fixed, the sharp interval in cell $i$ is obtained by intersecting its own interval
with the requirement that the other rows supply the remainder. Every value is attained.
The second-column event total is then $\sum r_i-t$; normalization is not required.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Fact 1.21, p. 29, expresses averages under a finite cube law through its
density. The feasibility criterion for prescribed row and first-column event masses and the sharp
cell bounds are proved here. -/
theorem two_forecast_compatibility {I : Type*} [Fintype I] [DecidableEq I]
    (a b r : I → ℝ) (pa : ∀ i, 0 ≤ a i) (pb : ∀ i, 0 ≤ b i)
    (row : ∀ i, r i ∈ Set.Icc 0 (a i + b i)) (t : ℝ) :
    let l := fun i => max 0 (r i-b i); let u := fun i => min (a i) (r i)
    let fit := fun (x y : I → ℝ) => (∀ i, x i∈Set.Icc 0 (a i) ∧ y i∈Set.Icc 0 (b i) ∧
      x i+y i=r i) ∧ ∑ i,x i=t
    ((∃ x y,fit x y) ↔ t∈Set.Icc (∑ i,l i) (∑ i,u i)) ∧ ∀ i v,
      (∃ x y,fit x y ∧ x i=v) ↔ v∈Set.Icc (max (l i) (t-∑ j∈univ.erase i,u j))
        (min (u i) (t-∑ j∈univ.erase i,l j)) := by
  classical
  intro l u fit
  have le i : l i≤u i := max_le (le_min (pa i) (row i).1)
    (le_min (by linarith only [(row i).2]) (sub_le_self _ (pb i)))
  have get x y (h : fit x y) i : x i∈Set.Icc (l i) (u i) := by
    obtain ⟨⟨p,q⟩,⟨c,d⟩,e⟩ := h.1 i
    exact ⟨max_le p (by linarith),le_min q (by linarith)⟩
  have give x (h : ∀ i,x i∈Set.Icc (l i) (u i)) (s : ∑ i,x i=t) :
      fit x (fun i => r i-x i) := by
    refine ⟨?_,s⟩; intro i; obtain ⟨lo,hi⟩ := h i
    obtain ⟨p,q⟩ := max_le_iff.mp lo; obtain ⟨c,d⟩ := le_min_iff.mp hi
    exact ⟨⟨p,c⟩,⟨sub_nonneg.mpr d,by linarith⟩,by ring⟩
  constructor
  · constructor
    · rintro ⟨x,y,h⟩; rw [←h.2]; exact ⟨sum_le_sum (fun i _ => (get x y h i).1),
        sum_le_sum (fun i _ => (get x y h i).2)⟩
    · rintro ⟨lo,hi⟩; obtain ⟨x,h,s⟩ := boxSum univ l u (fun i _ => le i) t lo hi
      exact ⟨x,_,give x (fun i => h i (mem_univ _)) s⟩
  · intro i v; constructor
    · rintro ⟨x,y,h,rfl⟩; have z := sum_erase_add (s := univ) x (mem_univ i)
      rw [h.2] at z; have low := sum_le_sum (s := univ.erase i) (fun j _ => (get x y h j).1)
      have high := sum_le_sum (s := univ.erase i) (fun j _ => (get x y h j).2)
      exact ⟨max_le (get x y h i).1 (by linarith),le_min (get x y h i).2 (by linarith)⟩
    · rintro ⟨lo,hi⟩; obtain ⟨a1,a2⟩ := max_le_iff.mp lo; obtain ⟨b1,b2⟩ := le_min_iff.mp hi
      obtain ⟨x,h,s⟩ := boxSum (univ.erase i) l u (fun j _ => le j) (t-v)
        (by linarith) (by linarith)
      let z := Function.update x i v
      have zv : z i=v := Function.update_self ..
      have same j (mem : j∈univ.erase i) : z j=x j := Function.update_of_ne (ne_of_mem_erase mem) ..
      refine ⟨z,_,give z (fun j => ?_) ?_,zv⟩
      · by_cases e : j=i
        · subst j; rw [zv]; exact ⟨a1,b1⟩
        · have m := mem_erase.mpr ⟨e,mem_univ j⟩; rw [same j m]; exact h j m
      · rw [←sum_erase_add _ z (mem_univ i),sum_congr rfl same,zv,s]; ring

end MathlibExt.Probability
