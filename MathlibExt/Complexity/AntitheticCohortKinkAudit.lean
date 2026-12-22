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

private theorem stencilOfHinge (x u v d : ℝ) (pd : 0 < d) :
    let F := fun t : ℝ => u*t+v*max 0 (t-x)
    F (x+2*d)-2*F x+F (x-2*d)=2*d*v ∧
      -(F (x+2*d))^2+4*(F (x+d))^2-6*(F x)^2+4*(F (x-d))^2-(F (x-2*d))^2=4*d*u*x*v := by
  intro F; dsimp only [F]; rw [sub_self,max_self,max_eq_right (by linarith only [pd] : 0≤x+2*d-x),
    max_eq_left (by linarith only [pd] : x-2*d-x≤0),max_eq_right (by linarith only [pd] : 0≤x+d-x),
    max_eq_left (by linarith only [pd] : x-d-x≤0)]; constructor <;> ring

/-- **Repeating a joint threshold success resolves both the frequency and sharing of a class.**
A finite set of hidden classes has known distinct interior cut locations $x_i$, positive masses
summing to one, and class-specific sharing probabilities $0<r_i\le1$. Within a class the two
threshold uniforms are independent or antithetic according to that probability. At a setting
$t$, compare cutoffs $t$ and $1-x_i$. Repeat the pair experiment independently within the same
class. Read the chance of one joint success and the chance of two joint successes. Fix a real
step $d>0$ with every $x_i\pm2d$ in $[0,1]$ and every distinct pair of cuts at least $2d$ apart.
The five local settings $x_i+jd$ for $j=-2,-1,0,1,2$ identify every mass and sharing rate, even
when one class shares completely. Total-mass normalization is not needed for the algebraic fit.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, gives the finite product law for independent
sampling. The paired-threshold sharing audit is proved here. -/
theorem antithetic_cohort_kink_audit {I : Type} [Fintype I] (x w r W R : I → ℝ) (d : ℝ)
    (pd : 0 < d) (box : ∀ i, 2 * d ≤ x i ∧ x i + 2 * d ≤ 1)
    (apart : ∀ i j, i ≠ j → 2 * d ≤ |x i - x j|)
    (pos : ∀ i, 0 < w i ∧ r i ∈ Ioc (0 : ℝ) 1) (alt : ∀ i, 0 < W i ∧ R i ∈ Ioc (0 : ℝ) 1) :
    let F := fun (q : I → ℝ) i t => (1-q i)*(1-x i)*t+q i*max 0 (t-x i)
    let read := fun (p q : I → ℝ) t => ((∑ i,p i*F q i t),∑ i,p i*(F q i t)^2)
    ((∀ i (j : Fin 5),let t := x i+((j.val:ℝ)-2)*d; read w r t=read W R t) ↔ w=W ∧ r=R) := by
  classical
  intro F read
  let S := fun (f : ℝ → ℝ) t => f (t+2*d)-2*f t+f (t-2*d)
  let T := fun (f : ℝ → ℝ) t => -f (t+2*d)+4*f (t+d)-6*f t+4*f (t-d)-f (t-2*d)
  have atom q i j : S (F q j) (x i)=(if j=i then 2*d*q i else 0) ∧
      T (fun t => (F q j t)^2) (x i)=(if j=i then 4*d*((1-q i)*(1-x i))*x i*q i else 0) := by
    by_cases eq : j=i
    · subst j; simpa only [S,T,F,ite_true] using stencilOfHinge (x i) ((1-q i)*(1-x i)) (q i) d pd
    · dsimp only [S,T,F]; simp only [ite_eq_right eq]; have h := apart i j (Ne.symm eq)
      rcases le_total (x i) (x j) with l|l
      · rw [abs_of_nonpos (sub_nonpos.mpr l)] at h
        repeat' rw [max_eq_left (by linarith only [h,pd,l])]
        constructor <;> ring
      · rw [abs_of_nonneg (sub_nonneg.mpr l)] at h
        repeat' rw [max_eq_right (by linarith only [h,pd,l])]
        constructor <;> ring
  have measure (p q : I → ℝ) i :
      S (fun t => (read p q t).1) (x i)=p i*(2*d*q i) ∧
        T (fun t => (read p q t).2) (x i)=p i*(4*d*((1-q i)*(1-x i))*x i*q i) := by
    have a := sum_congr (s₁ := (univ : Finset I)) rfl fun j _ => congrArg (p j*·) (atom q i j).1
    have b := sum_congr (s₁ := (univ : Finset I)) rfl fun j _ => congrArg (p j*·) (atom q i j).2
    simp only [mul_ite,mul_zero,sum_ite_eq',Finset.mem_univ,ite_true] at a b
    dsimp only [S,T] at a b
    simp only [mul_add,mul_sub,mul_neg,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      Finset.sum_neg_distrib,mul_left_comm] at a b
    dsimp only [S,T,read]; constructor
    · rw [←a]; simp only [mul_sum]; ring_nf
    · simp only [mul_sum]
      simp_rw [show ∀ p f : ℝ,p*(4*f)=4*(p*f) from fun _ _ => by ring,
        show ∀ p f : ℝ,p*(6*f)=6*(p*f) from fun _ _ => by ring] at b
      linear_combination b
  constructor
  · intro obs
    have pair i : w i*r i=W i*R i ∧ w i*r i*(1-r i)=W i*R i*(1-R i) := by
      have e (j : Fin 5) := obs i j
      have u := e 0; have v := e 1; have h := e 2; have l := e 3; have m := e 4
      norm_num at u v h l m
      have eq2 : S (fun t => (read w r t).1) (x i)=S (fun t => (read W R t).1) (x i) := by
        dsimp only [S]; rw [m,h,show x i-2*d=x i+ -(2*d) by ring,u]
      have eq4 : T (fun t => (read w r t).2) (x i)=T (fun t => (read W R t).2) (x i) := by
        dsimp only [T]; rw [m,l,h,show x i-d=x i+ -d by ring,v,show x i-2*d=x i+ -(2*d) by ring,u]
      rw [(measure ..).1,(measure ..).1] at eq2; rw [(measure ..).2,(measure ..).2] at eq4
      have mpos : 0<x i := by linarith only [(box i).1,pd]
      have low : 0<1-x i := by linarith only [(box i).2,pd]
      refine ⟨mul_left_cancel₀ (mul_pos (by norm_num : (0:ℝ)<2) pd).ne'
        (by linear_combination eq2),?_⟩
      apply mul_left_cancel₀ (mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ)<4) pd) low) mpos).ne'
      linear_combination eq4
    have same : r=R := by
      funext i; have e := (pair i).2; rw [←(pair i).1] at e
      have v := mul_left_cancel₀ (mul_pos (pos i).1 (pos i).2.1).ne' e; linarith only [v]
    subst R; exact ⟨funext fun i => mul_right_cancel₀ (pos i).2.1.ne' (pair i).1,rfl⟩
  · rintro ⟨rfl,rfl⟩ _ _; rfl

end MathlibExt.Probability
