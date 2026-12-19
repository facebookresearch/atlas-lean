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

/-- **The sum of the column medians tests simultaneous maximality for three laws.**
Three probability rows on the same finite alphabet have a joint table in which each pair
attains its largest possible agreement if and only if the sum of the pointwise medians is
at most one. In the joint table, for each symbol and each pair the mass where both equal
that symbol is the smaller of their two marginal masses. The criterion includes zero
masses, identical rows and the single-symbol alphabet.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.23(a), pp. 37–38, asks about total variation of two cube
laws. The criterion for attaining all three pairwise agreement bounds simultaneously is proved
here. -/
theorem three_law_maximal_coupling {I : Type*} [Fintype I] [Nonempty I]
    (p q r : I → ℝ) (pp : ∀ i, 0 ≤ p i) (pq : ∀ i, 0 ≤ q i) (pr : ∀ i, 0 ≤ r i)
    (mp : (∑ i, p i) = 1) (mq : (∑ i, q i) = 1) (mr : (∑ i, r i) = 1) :
    let d := fun i => min (p i) (min (q i) (r i))
    let med := fun i => min (p i) (q i)+min (q i) (r i)+min (p i) (r i)-2*d i
    (∑ i,med i)≤1 ↔ ∃ w : I → I → I → ℝ,(∀ i j k,0≤w i j k) ∧ ∀ i,
      (∑ j,∑ k,w i j k)=p i ∧ (∑ j,∑ k,w j i k)=q i ∧ (∑ j,∑ k,w j k i)=r i ∧
      (∑ k,w i i k)=min (p i) (q i) ∧ (∑ k,w k i i)=min (q i) (r i) ∧
      (∑ k,w i k i)=min (p i) (r i) := by
  classical
  intro d med
  have first {w : I → I → I → ℝ} (nn : ∀ i j k,0≤w i j k) i :
      (∑ k,w i i k)≤∑ j,∑ k,w i j k :=
        single_le_sum (fun j _ => sum_nonneg fun k _ => nn i j k) (mem_univ i)
  have second {w : I → I → I → ℝ} (nn : ∀ i j k,0≤w i j k) i :
      (∑ k,w i k i)≤∑ j,∑ k,w i j k :=
        sum_le_sum fun j _ => single_le_sum (fun k _ => nn i j k) (mem_univ i)
  constructor
  · intro bound
    let A := fun i => min (p i) (q i)-d i
    let B := fun i => min (q i) (r i)-d i
    let C := fun i => min (p i) (r i)-d i
    let P := fun i => p i-d i-A i-C i
    let Q := fun i => q i-d i-A i-B i
    let R := fun i => r i-d i-B i-C i
    let f := 1-∑ i,med i
    have df i : 0≤d i := le_min (pp i) (le_min (pq i) (pr i))
    have nf : 0≤f := sub_nonneg.mpr bound
    have facts i : 0≤A i ∧ 0≤B i ∧ 0≤C i ∧ 0≤P i ∧ 0≤Q i ∧ 0≤R i := by
      dsimp only [P,Q,R,A,B,C,d]; have h1 := pp i; have h2 := pq i; have h3 := pr i
      simp only [min_def]; split_ifs <;> constructor <;> (repeat' constructor) <;> linarith
    have normalize (x : I → ℝ) (nn : ∀ i,0≤x i) : ∃ u : I → ℝ,(∀ i,0≤u i) ∧ (∑ i,u i)=1 ∧
        ∀ i,(∑ j,x j)*u i=x i := by
      by_cases h : (∑ j,x j)=0
      · let b := Classical.arbitrary I; refine ⟨fun i => if i=b then 1 else 0,?_,by simp,?_⟩
        · intro i; dsimp only; split <;> norm_num
        · intro i; rw [h,zero_mul]
          exact ((sum_eq_zero_iff_of_nonneg (fun i _ => nn i)).mp h i (mem_univ _)).symm
      · refine ⟨fun i => x i/(∑ j,x j),
          fun i => div_nonneg (nn i) (sum_nonneg fun j _ => nn j),?_,?_⟩
        · rw [←sum_div,div_self h]
        · intro i; field_simp
    obtain ⟨u,nu,mu,su⟩ := normalize P (fun i => (facts i).2.2.2.1)
    obtain ⟨v,nv,mv,sv⟩ := normalize Q (fun i => (facts i).2.2.2.2.1)
    obtain ⟨z,nz,mz,sz⟩ := normalize R (fun i => (facts i).2.2.2.2.2)
    have common i : med i=d i+A i+B i+C i := by dsimp [med,A,B,C]; ring
    have massP : (∑ i,B i)+f=∑ i,P i := by
      dsimp only [f,P]; simp_rw [common,sum_add_distrib,sum_sub_distrib,mp]; ring
    have massQ : (∑ i,C i)+f=∑ i,Q i := by
      dsimp only [f,Q]; simp_rw [common,sum_add_distrib,sum_sub_distrib,mq]; ring
    have massR : (∑ i,A i)+f=∑ i,R i := by
      dsimp only [f,R]; simp_rw [common,sum_add_distrib,sum_sub_distrib,mr]; ring
    let w := fun i j k => (if i=j then if j=k then d i else 0 else 0)+
      (if i=j then A i*z k else 0)+(if j=k then B j*u i else 0)+
      (if i=k then C i*v j else 0)+f*u i*v j*z k
    have nn i j k : 0≤w i j k := by
      dsimp only [w]; obtain ⟨a,_,c,_,_,_⟩ := facts i; have b := (facts j).2.1
      have e := df i; have x := nu i; have y := nv j; have g := nz k
      split_ifs <;> positivity
    have row i : (∑ j,∑ k,w i j k)=p i := by
      dsimp only [w]; simp only [sum_add_distrib,sum_ite_irrel,sum_const_zero,
        sum_ite_eq,mem_univ,ite_true,←mul_sum,←sum_mul,mv,mz,mul_one]
      have e := su i; rw [←massP,add_mul] at e; dsimp only [P] at e; linarith only [e]
    have col i : (∑ j,∑ k,w j i k)=q i := by
      dsimp only [w]; simp only [sum_add_distrib,sum_ite_irrel,sum_const_zero,
        sum_ite_eq,sum_ite_eq',mem_univ,ite_true,←mul_sum,←sum_mul,mu,mz,mul_one]
      have e := sv i; rw [←massQ,add_mul] at e; dsimp only [Q] at e; linarith only [e]
    have dep i : (∑ j,∑ k,w j k i)=r i := by
      dsimp only [w]; simp only [sum_add_distrib,sum_ite_irrel,sum_const_zero,
        sum_ite_eq,sum_ite_eq',mem_univ,ite_true,←mul_sum,←sum_mul,mu,mv,mul_one]
      have e := sz i; rw [←massR,add_mul] at e; dsimp only [R] at e; linarith only [e]
    refine ⟨w,nn,fun i => ⟨row i,col i,dep i,?_,?_,?_⟩⟩
    · apply le_antisymm (le_min ((first nn i).trans_eq (row i))
        ((first (w := fun i j k => w j i k) (fun _ _ _ => nn ..) i).trans_eq (col i)))
      have b : (∑ k,((if i=k then d i else 0)+A i*z k)) ≤ (∑ k,w i i k) := by
        apply sum_le_sum; intro k _; dsimp only [w]; simp only [ite_true]; have := facts i
        split_ifs <;> nlinarith only [facts i,nf,mul_nonneg (facts i).2.1 (nu i),
          mul_nonneg (facts i).2.2.1 (nv i),
          mul_nonneg (mul_nonneg (mul_nonneg nf (nu i)) (nv i)) (nz k)]
      simpa [sum_add_distrib,←mul_sum,mz,A] using b
    · apply le_antisymm (le_min ((second (w := fun i j k => w j i k)
        (fun _ _ _ => nn ..) i).trans_eq (col i))
        ((second (w := fun i j k => w j k i) (fun _ _ _ => nn ..) i).trans_eq (dep i)))
      have b : (∑ k,((if k=i then d i else 0)+B i*u k)) ≤ (∑ k,w k i i) := by
        apply sum_le_sum; intro k _; dsimp only [w]; simp only [ite_true]; by_cases h : k=i
        · subst k; simp only [ite_true]
          nlinarith only [mul_nonneg (facts i).1 (nz i),mul_nonneg (facts i).2.2.1 (nv i),
            mul_nonneg (mul_nonneg (mul_nonneg nf (nu i)) (nv i)) (nz i)]
        · simp only [h,ite_false]
          nlinarith only [mul_nonneg (mul_nonneg (mul_nonneg nf (nu k)) (nv i)) (nz i)]
      simpa [sum_add_distrib,←mul_sum,mu,B] using b
    · apply le_antisymm (le_min ((second nn i).trans_eq (row i))
        ((first (w := fun i j k => w j k i) (fun _ _ _ => nn ..) i).trans_eq (dep i)))
      have b : (∑ k,((if i=k then d i else 0)+C i*v k)) ≤ (∑ k,w i k i) := by
        apply sum_le_sum; intro k _; dsimp only [w]; simp only [ite_true]; by_cases h : i=k
        · subst k; simp only [ite_true]
          nlinarith only [mul_nonneg (facts i).1 (nz i),mul_nonneg (facts i).2.1 (nu i),
            mul_nonneg (mul_nonneg (mul_nonneg nf (nu i)) (nv i)) (nz i)]
        · simp only [h,Ne.symm h,ite_false]
          nlinarith only [mul_nonneg (mul_nonneg (mul_nonneg nf (nu i)) (nv k)) (nz i)]
      simpa [sum_add_distrib,←mul_sum,mv,C] using b
  · rintro ⟨w,nn,h⟩
    have d0 i : w i i i≤d i := by
      have l := single_le_sum (s := univ) (f := w i i) (fun k _ => nn i i k) (mem_univ i)
      have r := single_le_sum (s := univ) (f := fun k => w k i i) (fun k _ => nn k i i) (mem_univ i)
      rw [(h i).2.2.2.1] at l; rw [(h i).2.2.2.2.1] at r
      exact le_min (le_min_iff.mp l).1 r
    let price := fun i j k => (if i=j then w i j k else 0)+(if j=k then w i j k else 0)+
      (if i=k then w i j k else 0)-(if i=j ∧ j=k then 2*w i j k else 0)
    have bound : (∑ i,∑ j,∑ k,price i j k)≤1 := by
      rw [←mp]; apply sum_le_sum; intro i _; rw [←(h i).1]; apply sum_le_sum; intro j _
      apply sum_le_sum; intro k _; dsimp only [price]; split_ifs <;> grind
    have formula : (∑ i,∑ j,∑ k,price i j k)=(∑ i,∑ k,w i i k)+(∑ i,∑ k,w k i i)+
        (∑ i,∑ k,w i k i)-∑ i,2*w i i i := by
      dsimp only [price]; simp only [sum_sub_distrib,sum_add_distrib,sum_ite_irrel,sum_const_zero,
        ite_and,sum_ite_eq,mem_univ,ite_true]; rw [sum_comm (f := fun i j => w i j j)]
    rw [formula] at bound; simp_rw [(h _).2.2.2.1,(h _).2.2.2.2.1,(h _).2.2.2.2.2] at bound
    dsimp only [med]; simp only [sum_add_distrib,sum_sub_distrib]
    linarith only [bound,sum_le_sum (s := univ) (fun i _ => mul_le_mul_of_nonneg_left (d0 i)
      (by norm_num : (0:ℝ)≤2))]

end MathlibExt.Probability
