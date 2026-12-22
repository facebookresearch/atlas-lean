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
open Finset Set
open scoped BigOperators

/-- **Four support widths measure overlapping coordinates of two linear sign scores.**
Over all assignments of signs let $W(c)$ be the difference between maximum and minimum
of the linear score with coefficients $c$. The sum of $\min(|a_i|,|b_i|)$ is one fourth
of $2W(a)+2W(b)-W(a+b)-W(a-b)$. The joint support fills the product of the two marginal
supports exactly when this overlap is zero. These support conclusions do not require
uniform probabilities, only that all sign assignments be available.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.20, p. 37, asks about the square of a cube score supported on
Fourier level one. The four-width overlap identity and the rectangular support criterion for two
scores is proved here. -/
theorem sign_score_overlap_widths {I : Type*} [Fintype I] (a b : I → ℝ) :
    let F := fun (c : I → ℝ) (x : I → Bool) => ∑ i,if x i then c i else -c i
    let W := fun c : I → ℝ => 2*∑ i,|c i|
    let H := ∑ i,min |a i| |b i|
    let box := ∀ x y,∃ z,F a z=F a x ∧ F b z=F b y
    (∀ c,IsGreatest {v : ℝ | ∃ x y,v=F c x-F c y} (W c)) ∧
      2*W a+2*W b-W (a+b)-W (a-b)=4*H ∧ (box ↔ H=0) := by
  classical
  intro F W H box
  let L := fun c : I → ℝ => ∑ i,|c i|
  let hi := fun (c : I → ℝ) i => decide (0≤c i)
  let lo := fun (c : I → ℝ) i => !(hi c i)
  have up c : F c (hi c)=L c := by
    apply sum_congr rfl; intro i _; by_cases h : 0≤c i
    · simp [hi,h,abs_of_nonneg h]
    · simp [hi,h,abs_of_neg (lt_of_not_ge h)]
  have down c : F c (lo c)= -L c := by
    dsimp only [F,L]; rw [←sum_neg_distrib]; apply sum_congr rfl; intro i _
    by_cases h : 0≤c i
    · simp [hi,lo,h,abs_of_nonneg h]
    · simp [hi,lo,h,abs_of_neg (lt_of_not_ge h)]
  have top c x : F c x≤L c := by
    apply sum_le_sum; intro i _; split_ifs <;> first | exact le_abs_self _ | exact neg_le_abs _
  have low c x : -L c≤F c x := by
    dsimp only [L,F]; rw [←sum_neg_distrib]; apply sum_le_sum; intro i _
    split_ifs <;> first | exact neg_abs_le _ | exact neg_le_neg (le_abs_self _)
  have split (c d : I → ℝ) x : F (c+d) x=F c x+F d x ∧ F (c-d) x=F c x-F d x := by
    dsimp only [F]; rw [←sum_add_distrib,←sum_sub_distrib]; constructor <;>
      apply sum_congr rfl <;> intro i _ <;> split_ifs <;> simp <;> ring
  have cell i : 4*|a i|+4*|b i|-2*|a i+b i|-2*|a i-b i|=4*min |a i| |b i| := by
    simp only [abs,max_def,min_def]; split_ifs <;> linarith
  have identity : 2*W a+2*W b-W (a+b)-W (a-b)=4*H := by
    dsimp only [W,H,Pi.add_apply,Pi.sub_apply]; simp_rw [mul_sum,←sum_add_distrib,←sum_sub_distrib]
    apply sum_congr rfl; intro i _; linarith only [cell i]
  refine ⟨fun c => ⟨⟨hi c,lo c,by rw [up,down]; change 2*L c=L c- -L c; ring⟩,?_⟩,identity,?_⟩
  · rintro v ⟨x,y,rfl⟩; change _≤2*L c; linarith only [top c x,low c y]
  constructor
  · intro bb; obtain ⟨x,xa,xb⟩ := bb (hi a) (hi b)
    obtain ⟨y,ya,yb⟩ := bb (hi a) (lo b)
    have z := top (a+b) x; rw [(split a b x).1,xa,xb,up,up] at z
    have v := top (a-b) y; rw [(split a b y).2,ya,yb,up,down] at v
    have nn : 0≤H := sum_nonneg (fun i _ => le_min (abs_nonneg _) (abs_nonneg _))
    change 2*(2*L a)+2*(2*L b)-2*L (a+b)-2*L (a-b)=4*H at identity
    linarith only [identity,z,v,nn]
  · intro zero x y; let z := fun i => if a i=0 then y i else x i
    have dis i : a i=0 ∨ b i=0 := by
      have pos i : 0≤min |a i| |b i| := le_min (abs_nonneg _) (abs_nonneg _)
      have e := (sum_eq_zero_iff_of_nonneg (fun i _ => pos i)).mp zero i (Finset.mem_univ i)
      rcases le_total |a i| |b i| with l|r
      · exact Or.inl (abs_eq_zero.mp ((min_eq_left l).symm.trans e))
      · exact Or.inr (abs_eq_zero.mp ((min_eq_right r).symm.trans e))
    refine ⟨z,?_,?_⟩ <;> apply sum_congr rfl <;> intro i _
    · by_cases e : a i=0 <;> simp [z,e]
    · rcases dis i with h|h <;> simp [z,h]

end MathlibExt.Probability
