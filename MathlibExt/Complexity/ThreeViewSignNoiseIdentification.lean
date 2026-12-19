/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCube
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Probability
open BooleanCube Finset

/-- **Three noisy observations of a fair sign identify their rates up to a common sign.**
Given the hidden sign, observe three independent one-bit noise channels. The joint law
of signs $x,y,z$ is $(1+abxy+acxz+bcyz)/8$ for channel correlations $a,b,c\in[-1,1]$.
When the three rates are nonzero, a second triple has the same table exactly when it is
the original triple or its simultaneous negation. With a positive first rate the convention
is fixed, including when one or more channels are deterministic.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 2.40, p. 53, specifies one-bit noise at a given correlation.
The joint probability table for three conditionally independent observations of one fair hidden
sign and identification of nonzero rates up to a common sign are proved here. -/
theorem three_view_sign_noise_identification (a b c : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (hc : |c| ≤ 1) (na : a ≠ 0) (nb : b ≠ 0) (nc : c ≠ 0) :
    let K := fun (r : ℝ) (h x : Bool) => (1+r*cubeVal h*cubeVal x)/2
    let P := fun (r s t : ℝ) (x y z : Bool) => (∑ h : Bool,K r h x*K s h y*K t h z)/2
    (∀ x y z, 0 ≤ P a b c x y z) ∧ (∑ x,∑ y,∑ z,P a b c x y z)=1 ∧
      (∀ x y z, P a b c x y z=(1+a*b*cubeVal x*cubeVal y+a*c*cubeVal x*cubeVal z+
        b*c*cubeVal y*cubeVal z)/8) ∧
      (∀ r s t, P r s t=P a b c ↔ (r=a ∧ s=b ∧ t=c) ∨ (r= -a ∧ s= -b ∧ t= -c)) := by
  intro K P
  have form r s t x y z : P r s t x y z=(1+r*s*cubeVal x*cubeVal y+r*t*cubeVal x*cubeVal z+
      s*t*cubeVal y*cubeVal z)/8 := by dsimp only [P,K]; rw [Fintype.sum_bool]; simp; ring
  have nonneg r (h : |r| ≤ 1) (z x : Bool) : 0 ≤ K r z x := by
    have bounds := abs_le.mp h
    cases z <;> cases x <;> dsimp [K,cubeVal] <;> linarith [bounds.1,bounds.2]
  refine ⟨fun x y z => div_nonneg (sum_nonneg fun h _ => mul_nonneg (mul_nonneg (nonneg a ha h x)
    (nonneg b hb h y)) (nonneg c hc h z)) (by norm_num),?_,form a b c,?_⟩
  · simp_rw [Fintype.sum_bool,form]; simp; ring
  · intro r s t; constructor
    · intro eq
      have e x y z := congrFun (congrFun (congrFun eq x) y) z
      have a1 := e true true true; have a2 := e true true false
      have a3 := e true false true; have a4 := e false true true
      simp only [form,cubeVal_true,cubeVal_false,mul_one,mul_neg_one] at a1 a2 a3 a4
      have rs : r*s=a*b := by linarith only [a1,a2]
      have rt : r*t=a*c := by linarith only [a1,a3]
      have st : s*t=b*c := by linarith only [a1,a4]
      have sqr : r^2=a^2 := by
        apply mul_right_cancel₀ (mul_ne_zero nb nc)
        calc r^2*(b*c) = (r*s)*(r*t) := by rw [←st]; ring
             _ = a^2*(b*c) := by rw [rs,rt]; ring
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp sqr with h|h
      · left; rw [h] at rs rt; exact ⟨h,mul_left_cancel₀ na rs,mul_left_cancel₀ na rt⟩
      · right; rw [h] at rs rt
        refine ⟨h,mul_left_cancel₀ na ?_,mul_left_cancel₀ na ?_⟩ <;> linarith
    · rintro (⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩)
      · rfl
      · funext x y z; rw [form,form]; ring

end MathlibExt.Probability
