/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace InformationTheory
open Finset

/-- **Sharing the reference reading minimizes disagreement for weighted pairs of ordered cuts.**
Two references on the same finite ordered grid have identical marginal cumulative masses;
their coupling is arbitrary. For cutoffs $a,b$ compare whether each reference is at most
its own cutoff. Relative to reusing the first reference, the disagreement mass increases by
twice the smaller of the two oppositely directed crossing masses. Thus no nonnegative mix
of cutoff pairs gains by splitting the references. If every equal-cut pair has positive
weight and the atoms have positive mass, equality requires equal references on every atom,
even when some unequal-cut pairs are never used. Normalization of the weights is unnecessary.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise III.1, p. 329, considers paired success probabilities of tests.
Proved here: the crossing penalty and unique optimal coupling for ordered cutoff comparisons.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem rank_cut_reference_coupling {ι κ : Type*} [Fintype ι] [Fintype κ] [LinearOrder κ]
    (p : ι → ℝ) (r s : ι → κ) (v : κ → κ → ℝ) (pp : ∀ i, 0 < p i) (vn : ∀ a b, 0 ≤ v a b)
    (diag : ∀ a, 0 < v a a)
    (marg : ∀ a, (∑ i, if r i ≤ a then p i else 0) = ∑ i, if s i ≤ a then p i else 0) :
    let F := fun a => ∑ i,if r i≤a then p i else 0
    let U := fun a b => ∑ i,if r i≤a ∧ b<s i then p i else 0
    let V := fun a b => ∑ i,if a<r i ∧ s i≤b then p i else 0
    let C := fun (t : ι → κ) a b => ∑ i,if (r i≤a ↔ t i≤b) then 0 else p i
    let R := fun t => ∑ a,∑ b,v a b*C t a b
    (∀ a b,C r a b=|F a-F b| ∧ C s a b-C r a b=2*min (U a b) (V a b)) ∧
      R r≤R s ∧ (R r=R s ↔ ∀ i,r i=s i) := by
  classical
  intro F U V C R
  have mass a b : U a b-V a b=F a-F b := by
    dsimp only [F,U,V]; rw [marg b,←sum_sub_distrib,←sum_sub_distrib]; apply sum_congr rfl
    intro i _; by_cases x : r i≤a <;> by_cases y : s i≤b <;> simp [x,y,lt_of_not_ge,not_lt_of_ge]
  have orig a b (ab : a≤b) : C r a b=F b-F a := by
    dsimp only [C,F]; rw [←sum_sub_distrib]; apply sum_congr rfl; intro i _
    by_cases x : r i≤a
    · simp [x,x.trans ab]
    · by_cases y : r i≤b <;> simp [x,y]
  have mono a b (h : a≤b) : F a≤F b := by
    apply sum_le_sum; intro i _; by_cases x : r i≤a
    · simp [x,x.trans h]
    · by_cases y : r i≤b <;> simp [x,y,(pp i).le]
  have sym a b : C r a b=C r b a := by
    apply sum_congr rfl; intro i _; by_cases h : r i≤a <;> by_cases l : r i≤b <;> simp [h,l]
  have base a b : C r a b=|F a-F b| := by
    rcases le_total a b with h|h
    · rw [orig _ _ h,abs_of_nonpos (sub_nonpos.mpr (mono _ _ h))]; ring
    · rw [sym,orig _ _ h,abs_of_nonneg (sub_nonneg.mpr (mono _ _ h))]
  have split a b : C s a b=U a b+V a b := by
    rw [←sum_add_distrib]; apply sum_congr rfl; intro i _
    by_cases x : r i≤a <;> by_cases y : s i≤b <;> simp [x,y,lt_of_not_ge,not_lt_of_ge]
  have law a b : C s a b-C r a b=2*min (U a b) (V a b) := by
    rw [split,base,←mass]; rcases le_total (U a b) (V a b) with l|l
    · rw [min_eq_left l,abs_of_nonpos (sub_nonpos.mpr l)]; ring
    · rw [min_eq_right l,abs_of_nonneg (sub_nonneg.mpr l)]; ring
  have non a b : C r a b≤C s a b := by
    apply sub_nonneg.mp; rw [law]; apply mul_nonneg (by norm_num); apply le_min <;>
      apply sum_nonneg <;> intro i _ <;> split_ifs <;> first | exact (pp _).le | exact le_rfl
  have one a b : 0≤v a b*(C s a b-C r a b) := mul_nonneg (vn a b) (sub_nonneg.mpr (non _ _))
  have gap : R s-R r=∑ a,∑ b,v a b*(C s a b-C r a b) := by
    dsimp only [R]; simp_rw [mul_sub,sum_sub_distrib]
  refine ⟨fun a b => ⟨base a b,law a b⟩,sub_nonneg.mp (gap ▸ sum_nonneg
    (fun a _ => sum_nonneg (fun b _ => one a b))),⟨?_,?_⟩⟩
  · intro eq i; rw [eq,sub_self] at gap
    have rows := (sum_eq_zero_iff_of_nonneg (fun a _ => sum_nonneg (fun b _ => one a b))).mp
      gap.symm
    have same a : C s a a=0 := by
      have row := (sum_eq_zero_iff_of_nonneg (fun b _ => one a b)).mp
        (rows a (mem_univ _)) a (mem_univ _)
      have z := sub_eq_zero.mp ((mul_eq_zero.mp row).resolve_left (diag a).ne')
      rw [z,base,sub_self,abs_zero]
    have bycut a : r i≤a ↔ s i≤a := by
      have nn (j : ι) : 0≤(if (r j≤a ↔ s j≤a) then 0 else p j) := by
        split_ifs <;> first | exact (pp j).le | exact le_rfl
      have z := (sum_eq_zero_iff_of_nonneg (fun j _ => nn j)).mp (same a) i (mem_univ _)
      by_contra h; simp [h,(pp i).ne'] at z
    exact le_antisymm ((bycut (s i)).mpr le_rfl) ((bycut (r i)).mp le_rfl)
  · intro all; rw [show r=s from funext all]

end InformationTheory
