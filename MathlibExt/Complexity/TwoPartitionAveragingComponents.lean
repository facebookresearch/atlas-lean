/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.Logic.Relation
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Matrix
open scoped BigOperators

open Classical in
/-- **Two commuting finite partition averages resample within their common components.**
Let a finite site space have strictly positive masses, and label its sites in two ways. Each
conditional resampling step draws in proportion to mass among sites with the same label.
Connect sites whenever either label agrees. The steps commute exactly when a full sweep
resamples in proportion to mass on the whole connected component of the starting site.
For a sweep first by `a` then by `b`, the probability of going from $x$ to $y$ is the mass of $y$
times the mass of the intersection of the `a`-fiber of $x$ and the `b`-fiber of $y$, divided by
the product of those two fiber masses; this formula does not require commutation.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.7, p. 236, asks for projection and self-adjointness of
coordinate averaging on a product space. The commutation criterion for two arbitrary observation
partitions on a finite nonuniform space and the identification of the common two-pass kernel
with conditional resampling on connected components are proved here. -/
theorem two_partition_averaging_components {X A B : Type*} [Fintype X] [DecidableEq A]
    [DecidableEq B] (a : X → A) (b : X → B) (p : X → ℝ) (hp : ∀ x, 0 < p x) :
    let mass := fun (s : Finset X) => ∑ x∈s,p x
    let U := fun x => mass (univ.filter fun z => a z=a x)
    let V := fun x => mass (univ.filter fun z => b z=b x)
    let J := fun x y => (∑ z,if a z=a x ∧ b z=b y then p z else 0)/(U x*V y)
    let P : Matrix X X ℝ := fun x y => if a x=a y then p y/U x else 0
    let Q : Matrix X X ℝ := fun x y => if b x=b y then p y/V x else 0
    let R := Relation.EqvGen (fun x y => a x=a y ∨ b x=b y)
    let C := fun x => mass (univ.filter fun z => R x z)
    (∀ x y,(P*Q) x y=J x y*p y) ∧ ((P*Q=Q*P) ↔ ∀ x y,(P*Q) x y=
      if R x y then p y/C x else 0) := by
  classical
  intro mass U V J P Q R C
  have up x : 0<U x := sum_pos (fun z _ => hp z) ⟨x,by simp⟩
  have vp x : 0<V x := sum_pos (fun z _ => hp z) ⟨x,by simp⟩
  have step x y : (P*Q) x y=J x y*p y := by
    dsimp only [J]; rw [Matrix.mul_apply, sum_div,sum_mul]; apply sum_congr rfl; intro z _
    by_cases ax : a z=a x <;> by_cases byz : b z=b y
    · have v : V z=V y := by simp [V,byz]
      simp [P,Q,ax,byz,v]; ring
    all_goals simp [P,Q,ax,byz,Ne.symm]
  have rev x y : (Q*P) x y=J y x*p y := by
    dsimp only [J]; rw [Matrix.mul_apply,sum_div,sum_mul]; apply sum_congr rfl; intro z _
    by_cases ay : a z=a y <;> by_cases bx : b z=b x
    · have u : U z=U y := by simp [U,ay]
      simp [P,Q,ay,bx,u]; ring
    all_goals simp [P,Q,ay,bx,Ne.symm]
  have rows (x : X) : (∑ y,(P*Q) x y)=1 := by
    have rowQ z : (∑ y,Q z y)=1 := by
      have term y : Q z y=(if b y=b z then p y else 0)/V z := by
        by_cases same : b y=b z <;> simp [Q,same,eq_comm (a := b z) (b := b y)]
      simp_rw [term]; rw [←sum_div,←sum_filter]; exact div_self (vp z).ne'
    have rowP : (∑ y,P x y)=1 := by
      have term y : P x y=(if a y=a x then p y else 0)/U x := by
        by_cases same : a y=a x <;> simp [P,same,eq_comm (a := a x) (b := a y)]
      simp_rw [term]; rw [←sum_div,←sum_filter]; exact div_self (up x).ne'
    simp only [Matrix.mul_apply]; rw [sum_comm]; simp_rw [←mul_sum,rowQ,mul_one]; exact rowP
  have support x y (no : ¬R x y) : J x y=0 := by
    dsimp only [J]; rw [sum_eq_zero,zero_div]; intro z _; apply ite_eq_right
    rintro ⟨ax,bx⟩; exact no (.trans _ _ _ (.rel _ _ (Or.inl ax.symm)) (.rel _ _ (Or.inr bx)))
  have classes x y (r : R x y) : C x=C y := by
    have e z : R x z ↔ R y z := ⟨fun h => .trans _ _ _ (.symm _ _ r) h,fun h => .trans _ _ _ r h⟩
    dsimp only [C]; simp_rw [e]
  refine ⟨step,⟨?_,?_⟩⟩
  · intro commute
    have sym x y : J x y=J y x := by
      apply mul_right_cancel₀ (hp y).ne'; rw [←step,commute,rev]
    have const x y z (h : R y z) : J x y=J x z := by
      induction h with
      | rel y z rel =>
        rcases rel with aa|bb
        · rw [sym x y,sym x z]; simp [J,U,aa]
        · simp [J,V,bb]
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ left right => exact left.trans right
    intro x y; rw [step]; by_cases c : R x y
    · have mass1 := rows x
      have inside z : (P*Q) x z=if R x z then J x x*p z else 0 := by
        rw [step]; by_cases h : R x z <;> simp [h,const x x z,support]
      simp_rw [inside] at mass1; rw [←sum_filter,←mul_sum] at mass1
      have cp : 0<C x := sum_pos (fun z _ => hp z)
        ⟨x,mem_filter.mpr ⟨mem_univ _,show R x x from .refl _⟩⟩
      rw [ite_eq_left c,←const x x y c]; apply (eq_div_iff cp.ne').mpr
      change J x x*C x=1 at mass1; linear_combination p y*mass1
    · simp [c,support x y c]
  · intro formula; ext x y; rw [step,rev]; congr 1
    have Jval u v : J u v=if R u v then 1/C u else 0 := by
      apply mul_right_cancel₀ (hp v).ne'; rw [←step,formula]; split_ifs <;> ring
    rw [Jval,Jval]; by_cases h : R x y
    · simp [h,show R y x from .symm _ _ h,classes x y h]
    · simp [h,show ¬R y x from fun e => h (.symm _ _ e)]

end MathlibExt.Probability
