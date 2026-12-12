/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity

open Finset
open scoped BigOperators

open Classical in
/-- **Five moment identities for finite-product Fourier coefficients.**
Take independent draws from a full-support law on a finite alphabet, and a real
orthonormal product Fourier basis whose all-constant index is zero. A response mean is
its zero coefficient. Its second moment sums all squared coefficients; its variance omits
zero. For two real responses, summing coefficient products gives their cross moment,
and omitting zero gives their covariance. Coefficients are product-law correlations.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Proposition 8.16, p. 211. -/
theorem product_test_moment_formulas {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (n : ℕ) (p : A → Set.Ioc (0 : ℝ) 1) (o : B) (F : Module.Basis (Fin n → B) ℝ ((Fin n → A) → ℝ))
    (unit : ∀ x, F (fun _ => o) x = 1)
    (orth : ∀ u v, (∑ x : Fin n → A, (∏ i, (p (x i) : ℝ)) * F u x * F v x) =
      if u = v then 1 else 0) (f g : (Fin n → A) → ℝ) :
    let E := fun h : (Fin n → A) → ℝ => ∑ x, (∏ i, (p (x i) : ℝ)) * h x
    let c := fun h v => E (fun x => h x * F v x)
    let z := fun _ : Fin n => o
    E f = c f z ∧ E (fun x => f x^2) = (∑ v, c f v^2) ∧
      E (fun x => (f x-E f)^2) = (∑ v with v ≠ z, c f v^2) ∧
      E (fun x => f x*g x) = (∑ v, c f v*c g v) ∧
      E (fun x => (f x-E f)*(g x-E g)) = ∑ v with v ≠ z, c f v*c g v := by
  classical
  intro E c z; let w (x : Fin n → A) := ∏ i,(p (x i):ℝ)
  have expand (h : (Fin n → A) → ℝ) x : (∑ v,F.repr h v*F v x)=h x := by
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using congrFun (F.sum_repr h) x
  have co h v : c h v=F.repr h v := by
    change (∑ x,w x*(h x*F v x))=_
    conv_lhs => enter [2,x,2,1]; rw [← expand h x]
    simp only [sum_mul,mul_sum]; rw [sum_comm]
    have term u x : w x*(F.repr h u*F u x*F v x)=F.repr h u*(w x*F u x*F v x) := by ring
    have O u : (∑ y,w y*F u y*F v y)=if u=v then 1 else 0 := orth u v
    simp_rw [term, ← mul_sum,O]; simp [mul_ite]
  have mean h : E h=c h z := by simp [c,z,unit]
  have mass : (∑ x,w x)=1 := by simpa [w,z,unit] using orth z z
  have pl h l : E (fun x => h x*l x)=∑ v,c h v*c l v := by
    change (∑ x,w x*(h x*l x))=_; conv_lhs => enter [2,x,2,1]; rw [← expand h x]
    simp only [sum_mul,mul_sum]; rw [sum_comm]; apply sum_congr rfl; intro v _
    have term x : w x*(F.repr h v*F v x*l x)=F.repr h v*(w x*(l x*F v x)) := by ring
    simp_rw [term, ← mul_sum, ← co]; rfl
  have cov (h l : (Fin n → A) → ℝ) : E (fun x => (h x-E h)*(l x-E l))=∑ v with v≠z,c h v*c l v := by
    have sub : E (fun x => (h x-E h)*(l x-E l))=E (fun x => h x*l x)-E h*E l := by
      change (∑ x,w x*((h x-E h)*(l x-E l)))=_
      have term x : w x*((h x-E h)*(l x-E l))=
          w x*(h x*l x)-w x*h x*E l-w x*l x*E h+w x*(E h*E l) := by ring
      simp_rw [term,sum_add_distrib,sum_sub_distrib, ← sum_mul,mass,one_mul]
      change _-E h*E l-E l*E h+E h*E l=_; ring
    rw [sub,pl,mean h,mean l]; rw [filter_ne',sum_erase_eq_sub (mem_univ z)]
  exact ⟨mean f,by simpa only [pow_two] using pl f f,
    by simpa only [pow_two] using cov f f,pl f g,cov f g⟩

end MathlibExt.Complexity
