/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset
open scoped BigOperators symmDiff

/-- **Optimal lower sampling on a Walsh band is equivalent to exact band inner products.**
Let $B$ (the band) be a nonempty finite family of subsets of $\{0,\dots,n-1\}$, $p$ a
probability law on the cube, and $m(U)=\sum_x p(x)\chi_U(x)$. If
$t\sum_{S\in B}v_S^2\le\sum_x p(x)\bigl(\sum_{S\in B}v_S\chi_S(x)\bigr)^2$ for every $v$, then
$t\le1$ and $t\le1-|m(S\mathbin{\triangle}T)|$ for all distinct $S,T\in B$. The factor $t=1$ is
admissible precisely when $m(S\mathbin{\triangle}T)=0$ for all distinct $S,T\in B$; in that case
every band energy is preserved.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 3.41(a), p. 90, asks about reusing one batch to estimate
Fourier coefficients. The optimal population lower sampling bound over probability designs for a
Walsh band, the bound $1-|m(S\mathbin{\triangle}T)|$, and the criterion on symmetric differences
of distinct labels are proved here; this is not a sample-complexity bound from the exercise. -/
theorem walsh_band_sampling_design {n : ℕ} (B : Finset (Finset (Fin n))) (ne : B.Nonempty)
    (p : BoolCube n → ℝ) (mass : (∑ x, p x) = 1) (hp : ∀ x, 0 ≤ p x) :
    let m := fun S => ∑ x,p x*cubeChi n S x
    let score := fun (v : Finset (Fin n) → ℝ) x => ∑ S∈B,v S*cubeChi n S x
    let L := fun t : ℝ => ∀ v,t*(∑ S∈B,v S^2) ≤ ∑ x,p x*(score v x)^2
    (∀ t,L t → t≤1 ∧ ∀ S∈B,∀ T∈B,S≠T → t≤1-|m (S ∆ T)|) ∧
      (L 1 ↔ ∀ S∈B,∀ T∈B,S≠T → m (S ∆ T)=0) ∧
      (L 1 ↔ ∀ v,(∑ x,p x*(score v x)^2)=∑ S∈B,v S^2) ∧ L 0 := by
  classical
  intro m score L
  have mulchi A C x : cubeChi n A x*cubeChi n C x=cubeChi n (A ∆ C) x := by
    have e S : cubeChi n S x=∏ i,if i∈S then cubeVal (x i) else 1 := by simp [cubeChi]
    simp_rw [e]; rw [←prod_mul_distrib]; apply prod_congr rfl; intro i _
    by_cases iA : i∈A <;> by_cases iC : i∈C <;> simp [mem_symmDiff,iA,iC]
  have sqc A x : cubeChi n A x^2=1 := by rw [sq,cubeChi_mul_self]
  have test t (low : L t) S (hS : S∈B) T (hT : T∈B) (st : S≠T) (b : ℝ) :
      t*(1+b^2)≤1+b^2+2*b*m (S ∆ T) := by
    let v := fun A => (if A=S then (1:ℝ) else 0)+(if A=T then b else 0)
    have eval x : score v x=cubeChi n S x+b*cubeChi n T x := by
      simp [score,v,add_mul,sum_add_distrib,ite_mul,hS,hT]
    have dv A : v A^2=(if A=S then (1:ℝ) else 0)+(if A=T then b^2 else 0) := by
      dsimp [v]; split_ifs <;> simp_all
    have point x : p x*(cubeChi n S x+b*cubeChi n T x)^2=
        p x*(1+b^2)+2*b*(p x*cubeChi n (S ∆ T) x) := by
      rw [←mulchi]; linear_combination p x*(sqc S x)+p x*b^2*(sqc T x)
    have h := low v
    simp_rw [dv,sum_add_distrib,eval,point,sum_add_distrib,←sum_mul,←mul_sum,mass] at h
    simpa [hS,hT,m] using h
  have cap t (h : L t) : t≤1 := by
    obtain ⟨S,hS⟩ := ne; have z := h (fun A => if A=S then (1:ℝ) else 0)
    simpa [score,ite_pow,ite_mul,hS,sqc,mass] using z
  have cap2 t (h : L t) S (hS : S∈B) T (hT : T∈B) (st : S≠T) : t≤1-|m (S ∆ T)| := by
    rcases le_total 0 (m (S ∆ T)) with z|z
    · rw [abs_of_nonneg z]; linarith only [test t h S hS T hT st (-1)]
    · rw [abs_of_nonpos z]; linarith only [test t h S hS T hT st 1]
  have exactE (orth : ∀ S∈B,∀ T∈B,S≠T → m (S ∆ T)=0) v : (∑ x,p x*(score v x)^2)=∑ S∈B,v S^2 := by
    have exp x : p x*(score v x)^2=∑ S∈B,∑ T∈B,(v S*v T)*(p x*cubeChi n (S ∆ T) x) := by
      dsimp only [score]; simp_rw [sq,sum_mul,mul_sum]
      apply sum_congr rfl; intro S _
      apply sum_congr rfl; intro T _; rw [←mulchi]; ring
    simp_rw [exp]; rw [sum_comm]; apply sum_congr rfl; intro S hS; rw [sum_comm]; simp_rw [←mul_sum]
    change (∑ T∈B,v S*v T*m (S ∆ T))=_; rw [sum_eq_single_of_mem S hS]; · simp [m,mass,sq]
    intro T hT ne; rw [orth S hS T hT (Ne.symm ne),mul_zero]
  have iff : L 1 ↔ ∀ S∈B,∀ T∈B,S≠T → m (S ∆ T)=0 := by
    constructor
    · intro h S hS T hT st; have z := cap2 1 h S hS T hT st; exact abs_nonpos_iff.mp (by linarith)
    · intro h v; rw [one_mul,exactE h]
  refine ⟨fun t h => ⟨cap t h,cap2 t h⟩,iff,?_,?_⟩
  · exact ⟨fun h => exactE (iff.mp h),fun h v => by rw [one_mul,h]⟩
  · intro v; rw [zero_mul]; exact sum_nonneg (fun x _ => mul_nonneg (hp x) (sq_nonneg _))

end BooleanCube
