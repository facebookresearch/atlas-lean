/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset
open scoped BigOperators

/-- **Three repeated readings identify an ordered two-state binary observation channel.**
Let a latent bit have prevalence $0<p<1$. Conditional on it, three independent readings
have success probability $u$ or $v$, where $0\le u<v\le1$; weight $p$ goes on $v$. The eight
masses are nonnegative and sum to one. Write $a,b,c$ for the chances that the first one, two or
three readings respectively all succeed. The variance gap $b-a^2$ is positive. The sum of the two
channel probabilities is $(c-ab)/(b-a^2)$, their product is $a(u+v)-b$, and the prevalence is
$(a-u)/(v-u)$. For real $q,s,t$ with $s<t$, the same formula gives identical masses exactly when
$(q,s,t)=(p,u,v)$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.31(a), p. 239, discusses independent bits sampled at a latent
bias. The exact recovery of an arbitrary nondegenerate two-point bias law from three repeated
readings, including its ordered component probabilities and weight, is proved here. -/
theorem three_repeated_bit_identification (p u v : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hu : 0 ≤ u) (order : u < v) (hv : v ≤ 1) :
    let bit := fun (r : ℝ) (x : Bool) => if x then r else 1-r
    let law := fun (h i j : ℝ) (x y z : Bool) =>
      (1-h)*bit i x*bit i y*bit i z+h*bit j x*bit j y*bit j z
    let a := ∑ y : Bool,∑ z : Bool,law p u v true y z
    let b := ∑ z : Bool,law p u v true true z
    let c := law p u v true true true
    (∀ x y z,0≤law p u v x y z) ∧ (∑ x,∑ y,∑ z,law p u v x y z)=1 ∧
      0<b-a^2 ∧ (c-a*b)/(b-a^2)=u+v ∧ a*(u+v)-b=u*v ∧ (a-u)/(v-u)=p ∧
      ∀ q s t : ℝ,s<t →
        ((law q s t=law p u v) ↔ q=p ∧ s=u ∧ t=v) := by
  classical
  intro bit law a b c
  have single h i j : (∑ y : Bool,∑ z : Bool,law h i j true y z)=(1-h)*i+h*j := by
    simp [law,bit]; ring
  have pair h i j : (∑ z : Bool,law h i j true true z)=(1-h)*i^2+h*j^2 := by simp [law,bit]; ring
  have tri h i j : law h i j true true true=(1-h)*i^3+h*j^3 := by simp [law,bit]; ring
  have a0 : a=(1-p)*u+p*v := single ..
  have b0 : b=(1-p)*u^2+p*v^2 := pair ..
  have c0 : c=(1-p)*u^3+p*v^3 := tri ..
  have det : b-a^2=p*(1-p)*(v-u)^2 := by rw [a0,b0]; ring
  have pos : 0<b-a^2 :=
    det ▸ mul_pos (mul_pos hp.1 (sub_pos.mpr hp.2)) (sq_pos_of_pos (sub_pos.mpr order))
  have sumRule h i j (a₁ : a=(1-h)*i+h*j) (b₁ : b=(1-h)*i^2+h*j^2)
      (c₁ : c=(1-h)*i^3+h*j^3) : (c-a*b)/(b-a^2)=i+j := by
    apply (div_eq_iff pos.ne').mpr; rw [a₁,b₁,c₁]; ring
  have bits r (lo : 0≤r) (hi : r≤1) (x : Bool) : 0≤bit r x := by
    cases x <;> simp [bit,lo,sub_nonneg.mpr hi]
  have posL x y z : 0≤law p u v x y z := by
    have U := bits u hu (order.le.trans hv); have V := bits v (hu.trans order.le) hv
    dsimp only [law]
    exact add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hp.2.le) (U x))
      (U y)) (U z)) (mul_nonneg (mul_nonneg (mul_nonneg hp.1.le (V x)) (V y)) (V z))
  refine ⟨posL,?_,pos,sumRule p u v a0 b0 c0,?_,?_,?_⟩
  · simp [law,bit]; ring
  · rw [a0,b0]; ring
  · rw [a0]; apply (div_eq_iff (sub_pos.mpr order).ne').mpr; ring
  · intro q s t st; constructor
    · intro eq
      have a₁ := single q s t; have b₁ := pair q s t; have c₁ := tri q s t
      rw [eq] at a₁ b₁ c₁
      change a=_ at a₁; change b=_ at b₁; change c=_ at c₁
      have sm := (sumRule p u v a0 b0 c0).symm.trans (sumRule q s t a₁ b₁ c₁)
      have pr : u*v=s*t := by
        have x : a*(u+v)-b=u*v := by rw [a0,b0]; ring
        have y : a*(s+t)-b=s*t := by rw [a₁,b₁]; ring
        linarith only [x,y,congrArg (a*·) sm]
      have roots : (u-s)*(u-t)=0 := by nlinarith only [pr,congrArg (u*·) sm]
      rcases mul_eq_zero.mp roots with l|l
      · have us := sub_eq_zero.mp l; have tv : t=v := by linarith only [sm,us]
        refine ⟨?_,us.symm,tv⟩; subst s; subst t
        apply mul_right_cancel₀ (sub_pos.mpr order).ne'; linarith only [a₁,a0]
      · have ut := sub_eq_zero.mp l; linarith only [ut,sm,order,st]
    · rintro ⟨rfl,rfl,rfl⟩; rfl

end MathlibExt.Probability
