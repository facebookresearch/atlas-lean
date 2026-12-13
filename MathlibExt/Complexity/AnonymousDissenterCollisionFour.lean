/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Polynomial
open scoped BigOperators

private theorem panelIdentities (a b c d : ℝ) (pa : 0 < a) (pb : 0 < b) (pc : 0 < c) (pd : 0 < d) :
    let S := a+b+c+d; let R := 1/a+1/b+1/c+1/d; let P := a*b*c*d
    let t := (a+1/a)^2+(b+1/b)^2+(c+1/c)^2+(d+1/d)^2
    P*R=a*b*c+a*b*d+a*c*d+b*c*d ∧
      P*(S^2+R^2+8-t)=2*(P+1)*(a*b+a*c+a*d+b*c+b*d+c*d) := by
  dsimp only; constructor <;> field_simp [pa.ne',pb.ne',pc.ne',pd.ne'] <;> ring

/-- **A dissenter collision recovers four independent vote odds without naming a voter.**
Four independent voters have strictly interior probabilities of a positive vote. Read the
ratio of the two unanimity masses, and the probabilities of a single positive or a single
negative, each divided by the geometric mean of the two unanimity masses. In two independent
panels retain the total mass for which *both* have a sole dissenter and the dissenter is the
same voter, without retaining that name or either majority sign. Divide this mass by the
product of the unanimity masses. These four aggregate registers determine all vote odds up
to permutation. In the equations $x_i$ are positive odds divided by the square root of the
unanimity ratio, so their product is its reciprocal. The separate regression shows why the
four-voter conclusion cannot simply be used for five voters.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, describes sampling from independent finite
coordinates. The anonymous dissenter-collision calibration is derived here. -/
theorem anonymous_dissenter_collision_four (x y : Fin 4 → ℝ) (pos : ∀ i, 0 < x i ∧ 0 < y i) :
    let e := fun (u : Fin 4 → ℝ) => (∏ i,u i,∑ i,u i,∑ i,1/u i,∑ i,(u i+1/u i)^2)
    e x=e y ↔ univ.val.map x=univ.val.map y := by
  classical
  intro e
  have names (u : Fin 4 → ℝ) : (∏ i,(X-C (u i))).roots=univ.val.map u := by
    rw [←roots_multiset_prod_X_sub_C (univ.val.map u)]; congr 1
  constructor
  · intro obs; dsimp only [e] at obs; simp only [Prod.mk.injEq] at obs
    obtain ⟨p,s,r,t⟩ := obs
    have id (u : Fin 4 → ℝ) (pu : ∀ i,0<u i) := panelIdentities (u 0) (u 1) (u 2) (u 3)
      (pu 0) (pu 1) (pu 2) (pu 3)
    have ix := id x fun i => (pos i).1; have iy := id y fun i => (pos i).2
    let a := fun (u : Fin 4 → ℝ) => u 0+u 1+u 2+u 3
    let b := fun (u : Fin 4 → ℝ) => u 0*u 1+u 0*u 2+u 0*u 3+u 1*u 2+u 1*u 3+u 2*u 3
    let c := fun (u : Fin 4 → ℝ) => u 0*u 1*u 2+u 0*u 1*u 3+u 0*u 2*u 3+u 1*u 2*u 3
    let d := fun (u : Fin 4 → ℝ) => u 0*u 1*u 2*u 3
    have agg (u : Fin 4 → ℝ) (f : ℝ → ℝ) : (∑ i,f (u i))=f (u 0)+f (u 1)+f (u 2)+f (u 3) := by
      simp [Fin.sum_univ_succ,add_assoc]
    have prod (u : Fin 4 → ℝ) : (∏ i,u i)=d u := by simp [Fin.prod_univ_succ,d,mul_assoc]
    rw [prod,prod] at p
    have A : a x=a y := by simpa [a,Fin.sum_univ_succ,add_assoc] using s
    rw [agg x (1/·),agg y (1/·)] at r
    rw [agg x (fun z => (z+1/z)^2),agg y (fun z => (z+1/z)^2)] at t
    have cq := ix.1; change d x*_=c x at cq; rw [p,r] at cq
    have Cc : c x=c y := cq.symm.trans iy.1
    have bq := ix.2; change d x*((a x)^2+_^2+8-_) = 2*(d x+1)*b x at bq
    rw [p,A,r,t] at bq
    have B : b x=b y := mul_left_cancel₀ (by dsimp [d]; positivity [(pos 0).2,(pos 1).2,
      (pos 2).2,(pos 3).2] : 2*(d y+1)≠0) (bq.symm.trans iy.2)
    have form (u : Fin 4 → ℝ) : (∏ i,(X-C (u i)))=
        X^4-C (a u)*X^3+C (b u)*X^2-C (c u)*X+C (d u) := by
      simp [a,b,c,d,Fin.prod_univ_succ]; ring
    rw [←names,←names,form,form,A,B,Cc,p]
  · intro perm
    have moment (f : ℝ → ℝ) : (∑ i,f (x i))=∑ i,f (y i) := by
      rw [sum_eq_multiset_sum,sum_eq_multiset_sum]
      have eq := congrArg (Multiset.map f) perm
      simpa only [Multiset.map_map,Function.comp_def] using congrArg Multiset.sum eq
    have P := congrArg Multiset.prod perm
    dsimp only [e]; simp only [Prod.mk.injEq]
    exact ⟨P,moment id,moment (1/·),moment (fun z => (z+1/z)^2)⟩

end MathlibExt.Probability
