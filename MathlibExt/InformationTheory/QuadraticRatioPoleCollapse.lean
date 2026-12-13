/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Pole cancellation in a gain-distorted folded ratio

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.2.4, Construction 5.23, p. 148. Vadhan folds several polynomial evaluations into a code symbol.
This meter divides their change by the current symbol and applies an unreported gain.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.QuadraticRatioPoleCollapse

/-- **Homogeneous reading of a gain-scaled forward ratio of a monic quadratic.**
Write the word as $(x-a)(x-a-h)+e$ at stride $h$. The numerator of the
reading is the gain times half the forward difference, $gh(x-a)$; the
denominator is the current word value. Readings are compared only by cross
multiplication, including at keys where a denominator is zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.2.4, Construction 5.23, p. 148. Vadhan groups adjacent evaluations into folded symbols. A
single uncalibrated relative increment here discards their common scale. -/
noncomputable def meter (a h e g x : ℝ) := (g*h*(x-a),(x-a)*(x-a-h)+e)

/-- **Only cancellation of the forward-difference zero hides a quadratic stride.**
Both fits have real word parameters, strictly positive strides and strictly
positive gains. Compare cross products at zero, plus and minus one, and two.
They match exactly when the gain-stride products, the locations $a+h$, and
the parameters $e$ agree, and either the locations $a$ agree or $e=0$.
These conditions give equality at every real key. In the noncancelling case
both strides and gains are therefore fixed; when $e=0$, every positive new
stride can be fitted by preserving the remaining pole and gain-stride product.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.2.4, Construction 5.23, p. 148. Vadhan uses folded polynomial words. This loss of calibration
results from one common zero of the ratio coordinates rather than a change in message degree. -/
theorem calibrate (a h e g A H E G : ℝ) (positive : 0 < h ∧ 0 < g ∧ 0 < H ∧ 0 < G) :
    let agrees := fun a h e g A H E G (x : ℝ) ↦
      (meter a h e g x).1*(meter A H E G x).2=(meter A H E G x).1*(meter a h e g x).2
    ((∀ x∈[(0:ℝ),1,-1,2],agrees a h e g A H E G x) ↔
      g*h=G*H ∧ a+h=A+H ∧ e=E ∧ (a=A ∨ e=0)) ∧
      ((∀ x∈[(0:ℝ),1,-1,2],agrees a h e g A H E G x) ↔ ∀ x,agrees a h e g A H E G x) ∧
      ∀ k>0,∀ x,agrees a h 0 g (a+h-k) k 0 (g*h/k) x := by
  intro agrees
  have need (o : ∀ x∈[(0:ℝ),1,-1,2],agrees a h e g A H E G x) :
      g*h=G*H ∧ a+h=A+H ∧ e=E ∧ (a=A ∨ e=0) := by
    have z := o 0 (by simp)
    have p := o 1 (by simp)
    have m := o (-1) (by simp)
    have t := o 2 (by simp)
    dsimp [agrees,meter] at z p m t
    have mult : g*h=G*H := by linear_combination (t-3*p+3*z-m)/6
    rw [←mult] at z p m t
    have ng := (mul_pos positive.2.1 positive.1).ne'
    have reduce (x : ℝ) (q : g*h*(x-a)*((x-A)*(x-A-H)+E)=g*h*(x-A)*((x-a)*(x-a-h)+e)) :
        (x-a)*((x-A)*(x-A-H)+E)=(x-A)*((x-a)*(x-a-h)+e) := by
      apply mul_left_cancel₀ ng; linear_combination q
    have Z := reduce _ z; have P := reduce _ p; have M := reduce _ m
    have pole : a+h=A+H := by linear_combination (P+M-2*Z)/2
    have eq : e=E := by linear_combination -(P-M)/2-(a+A)*pole
    have zero : e*(a-A)=0 := by linear_combination -Z+a*A*pole+a*eq
    rcases mul_eq_zero.mp zero with l|l
    · exact ⟨mult,pole,eq,Or.inr l⟩
    · exact ⟨mult,pole,eq,Or.inl (sub_eq_zero.mp l)⟩
  have suff (o : g*h=G*H ∧ a+h=A+H ∧ e=E ∧ (a=A ∨ e=0)) (x : ℝ) : agrees a h e g A H E G x := by
    rcases o with ⟨m,p,rfl,z⟩; dsimp [agrees,meter]; rw [←m]; rcases z with rfl|rfl
    · have eq := add_left_cancel p; rw [eq]
    · linear_combination g*h*(x-a)*(x-A)*p
  refine ⟨⟨need,fun h x _ ↦ suff h x⟩,⟨fun h ↦ suff (need h),fun h x _ ↦ h x⟩,?_⟩
  intro k pk x; dsimp [agrees,meter]; field_simp [pk.ne']; ring

end MathlibExt.InformationTheory.QuadraticRatioPoleCollapse
