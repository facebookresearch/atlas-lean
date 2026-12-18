/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Uniformly unbiased one-inspection scores and their minimax second moment -/

@[expose] public section
namespace OneRead
open Finset

/-- **A one-read estimate is unbiased when its mean is the target score on every sign input.**
The index distribution does not depend on the hidden vector. The response may be
any rational value depending on both the sampled index and the sign read there.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source supplies finite random
computations. The score experiment is local. Defined here. -/
def Fair {I : Type*} [Fintype I] (a p : I → ℚ) (h : I → Bool → ℚ) :=
  ∀ x : I → Bool,(∑ i,p i*h i (x i))=∑ i,if x i then a i else -a i

/-- **Sampling in proportion to absolute weight uniquely minimizes the worst second moment.**
On a nonempty finite index set, unbiasedness fixes each weighted response difference and one
baseline sum. At the
two opposite input vectors aligning all coefficients, the mean has magnitude equal
to the total absolute weight. Attaining its squared bound forces zero response
variance at both vectors, hence fixes both outputs at every index and the sampling
probabilities. We treat positive sampling probabilities and nonzero coefficients.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book supplies finite random
choices. The uniform score bound and inverse are local. Proved here. -/
theorem optimal {I : Type*} [Fintype I] [Nonempty I] (a : I → ℚ) (nz : ∀ i, a i ≠ 0) :
    let L := ∑ i,|a i|
    let sign := fun i => decide (0<a i)
    let response := fun i b => if b=sign i then L else -L
    let moment := fun (p : I → ℚ) (h : I → Bool → ℚ) (x : I → Bool) => ∑ i,p i*(h i (x i))^2
    (∀ p h,Fair a p h ↔ (∑ i,p i*h i false)=∑ i,-a i ∧ ∀ i,p i*(h i true-h i false)=2*a i) ∧
      ((∑ i,|a i|/L)=1 ∧ Fair a (fun i => |a i|/L) response) ∧
      ∀ p h,(∀ i,0<p i) → (∑ i,p i)=1 → Fair a p h →
        (∃ x,L^2 ≤ moment p h x) ∧
        ((∀ x,moment p h x ≤ L^2) ↔ (∀ i,p i=|a i|/L) ∧ h=response) := by
  classical
  intro L sign response moment
  have lp : 0<L := sum_pos (fun i _ => abs_pos.mpr (nz i)) univ_nonempty
  have crit p h : Fair a p h ↔
      (∑ i,p i*h i false)=∑ i,-a i ∧ ∀ i,p i*(h i true-h i false)=2*a i := by
    constructor
    · intro fair; have base : (∑ i,p i*h i false)=∑ i,-a i := fair (fun _ => false)
      refine ⟨base,?_⟩; intro j
      let x := fun i => decide (i=j)
      have obs : (∑ i,p i*h i (x i))-(∑ i,p i*h i false)=
          (∑ i,if x i then a i else -a i)-(∑ i,-a i) := congrArg₂ (·-·) (fair x) base
      rw [←sum_sub_distrib,←sum_sub_distrib] at obs
      have l i : p i*h i (x i)-p i*h i false=if i=j then p i*(h i true-h i false) else 0 := by
        by_cases e : i=j <;> simp [x,e,mul_sub]
      have r i : (if x i then a i else -a i)-(-a i)=if i=j then 2*a i else 0 := by
        by_cases e : i=j <;> simp [x,e,two_mul]
      simp_rw [l,r] at obs; simpa using obs
    · rintro ⟨base,delta⟩ x
      have e i : p i*h i (x i)=p i*h i false+(if x i then a i else -a i)-(-a i) := by
        have t := delta i; cases x i <;> simp; linarith
      simp_rw [e]; rw [sum_sub_distrib,sum_add_distrib,base]; ring
  have value i b : (|a i|/L)*response i b=if b then a i else -a i := by
    rcases lt_or_gt_of_ne (nz i) with neg|pos
    · cases b <;> simp [response,sign,neg.not_gt,abs_of_neg neg,lp.ne']
    · cases b <;> simp [response,sign,pos,abs_of_pos pos,lp.ne']
  refine ⟨crit,⟨by rw [←sum_div]; exact div_self lp.ne',
    fun x => sum_congr rfl (fun i _ => value i (x i))⟩,?_⟩
  intro p h pp norm fair
  let vec := fun (b : Bool) i => if b then sign i else !(sign i)
  let goal' := fun b : Bool => if b then L else -L
  have avg b : (∑ i,p i*h i (vec b i))=goal' b := by
    rw [fair (vec b)]; cases b
    · change _= -(∑ i,|a i|); rw [←sum_neg_distrib]; apply sum_congr rfl; intro i _
      rcases lt_or_gt_of_ne (nz i) with lt|gt
      · simp [vec,sign,lt.not_gt,abs_of_neg lt]
      · simp [vec,sign,gt,abs_of_pos gt]
    · apply sum_congr rfl; intro i _; rcases lt_or_gt_of_ne (nz i) with lt|gt
      · simp [vec,sign,lt.not_gt,abs_of_neg lt]
      · simp [vec,sign,gt,abs_of_pos gt]
  have var b : ∑ i,p i*(h i (vec b i)-goal' b)^2=moment p h (vec b)-L^2 := by
    have term i : p i*(h i (vec b i)-goal' b)^2=p i*(h i (vec b i))^2-
        (p i*h i (vec b i))*(2*goal' b)+p i*(goal' b)^2 := by ring
    simp_rw [term]; rw [sum_add_distrib,sum_sub_distrib,←sum_mul,←sum_mul,avg,norm]; cases b <;>
      simp [moment,goal'] <;> ring
  have nn b i (_m : i ∈ univ) : 0 ≤ p i*(h i (vec b i)-goal' b)^2 :=
    mul_nonneg (pp i).le (sq_nonneg _)
  refine ⟨⟨vec true,by have l := sum_nonneg (nn true); rw [var] at l; linarith⟩,?_⟩; constructor
  · intro bound
    have point b i : h i (vec b i)=goal' b := by
      have eq : (∑ j,p j*(h j (vec b j)-goal' b)^2)=0 :=
        le_antisymm (by rw [var]; linarith [bound (vec b)]) (sum_nonneg (nn b))
      have z := (sum_eq_zero_iff_of_nonneg (nn b)).1 eq i (mem_univ _)
      rcases mul_eq_zero.mp z with l|r; · exact ((pp i).ne' l).elim
      nlinarith [sq_nonneg (h i (vec b i)-goal' b)]
    have same : h=response := by
      funext i b; have l := point true i; have r := point false i
      cases e : sign i <;> cases b <;> simp_all [vec,goal',response]
    refine ⟨?_,same⟩; intro i; apply (eq_div_iff lp.ne').2; have d := ((crit p h).1 fair).2 i
    rw [same] at d; rcases lt_or_gt_of_ne (nz i) with lt|gt
    · simp [response,sign,lt.not_gt,abs_of_neg lt] at d ⊢; linarith
    · simp [response,sign,gt,abs_of_pos gt] at d ⊢; linarith
  · rintro ⟨_,rfl⟩ x; have e i : (response i (x i))^2=L^2 := by dsimp [response]; split_ifs <;> ring
    dsimp only [moment]; simp_rw [e]; rw [←sum_mul,norm,one_mul]

end OneRead
