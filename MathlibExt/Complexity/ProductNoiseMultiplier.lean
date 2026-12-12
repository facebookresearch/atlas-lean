/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity

open Finset
open scoped BigOperators

open Classical in
/-- **Fourier multipliers for independent retain-or-redraw noise.**
Let the inputs be independent draws from a full-support law on a finite alphabet. Use
an orthonormal product Fourier basis with one distinguished constant symbol function.
In each position independently keep the input with probability $r\in[0,1]$, otherwise
redraw that symbol. In the expansion of the conditional mean, the coefficient of each
basis product is multiplied by $r^k$, where $k$ counts its nonconstant factors. The
mean product of the original and noisy scores is the sum of the same multipliers times
the squared coefficients.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Proposition 8.28, pp. 214–215. -/
theorem product_noise_multiplier {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    [DecidableEq B] (n : ℕ) (p : A → Set.Ioc (0 : ℝ) 1) (φ : B → A → ℝ) (o : B)
    (unit : ∀ t, φ o t = 1) (orth : ∀ j k, (∑ t, (p t : ℝ) * φ j t * φ k t) =
      if j = k then 1 else 0) (basis : Module.Basis (Fin n → B) ℝ ((Fin n → A) → ℝ))
    (bp : ∀ v x, basis v x = ∏ i, φ (v i) (x i)) (f : (Fin n → A) → ℝ) (r : Set.Icc (0 : ℝ) 1) :
    let S := fun v : Fin n → B => univ.filter fun i => v i ≠ o
    let K := fun a t : A => (if t=a then (r:ℝ) else 0) + (1-(r:ℝ))*p t
    let noise := fun x : Fin n → A => ∑ y : Fin n → A, f y * ∏ i, K (x i) (y i)
    let c := fun v => basis.repr f v
    (∀ x, noise x = ∑ v, (r:ℝ)^(S v).card * c v * basis v x) ∧
      (∑ x : Fin n → A, (∏ i, (p (x i):ℝ)) * f x * noise x) = ∑ v, (r:ℝ)^(S v).card * c v^2 := by
  classical
  intro S K noise c
  have expand x : (∑ v,c v*basis v x)=f x := by
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,c] using congrFun (basis.sum_repr f) x
  have avg j : (∑ t, φ j t*(p t:ℝ))=if j=o then 1 else 0 := by
    simpa [unit,mul_comm] using orth j o
  have step (j : B) a : (∑ t,φ j t*K a t)=(if j=o then 1 else (r:ℝ))*φ j a := by
    dsimp only [K]; simp only [mul_add,sum_add_distrib,mul_ite,mul_zero,sum_ite_eq',mem_univ,
      ite_true]; simp_rw [show ∀ t,φ j t*((1-(r:ℝ))*p t)=(1-(r:ℝ))*(φ j t*p t) by intro; ring,
        ← mul_sum,avg]; by_cases e : j=o <;> simp [e,unit]; ring
  have diag v (x : Fin n → A) : (∑ y : Fin n → A,basis v y*∏ i,K (x i) (y i))=
      (r:ℝ)^(S v).card*basis v x := by
    simp only [bp, ← prod_mul_distrib]; rw [← Fintype.prod_sum (fun i a => φ (v i) a*K (x i) a)]
    simp_rw [step,prod_mul_distrib]; congr 1
    calc _ = ∏ i,if v i≠o then (r:ℝ) else 1 := by simp only [ite_not]
         _ = ∏ _i ∈ S v,(r:ℝ) := (prod_filter ..).symm
         _ = _ := by simp
  have ev x : noise x=∑ v,(r:ℝ)^(S v).card*c v*basis v x := by
    dsimp only [noise]; conv_lhs => enter [2,y,1]; rw [← expand y]
    simp only [sum_mul,mul_assoc]; rw [sum_comm]; simp_rw [← mul_sum,diag]
    apply sum_congr rfl; intros; ring
  refine ⟨ev,?_⟩; let w (x : Fin n → A) := ∏ i,(p (x i):ℝ)
  have inner u v : (∑ x : Fin n → A,w x*basis u x*basis v x) = if u=v then 1 else 0 := by
    simp only [w,bp, ← prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i t => (p t:ℝ)*φ (u i) t*φ (v i) t)]; simp_rw [orth]
    by_cases e : u=v
    · simp [e]
    · obtain ⟨i,h⟩ := Function.ne_iff.mp e
      rw [prod_eq_zero (mem_univ i) (ite_eq_right h),ite_eq_right e]
  have coeff v : (∑ x : Fin n → A,w x*f x*basis v x)=c v := by
    conv_lhs => enter [2,x,1,2]; rw [← expand x]
    simp only [mul_sum,sum_mul]; rw [sum_comm]
    have fac u x : w x*(c u*basis u x)*basis v x=c u*(w x*basis u x*basis v x) := by ring
    simp_rw [fac, ← mul_sum,inner]; simp [mul_ite]
  change (∑ x,w x*f x*noise x)=_; simp_rw [ev,mul_sum]; rw [sum_comm]
  apply sum_congr rfl; intro v _
  have fac x : w x*f x*((r:ℝ)^(S v).card*c v*basis v x)=
      ((r:ℝ)^(S v).card*c v)*(w x*f x*basis v x) := by ring
  simp_rw [fac, ← mul_sum,coeff]; ring

end MathlibExt.Complexity
