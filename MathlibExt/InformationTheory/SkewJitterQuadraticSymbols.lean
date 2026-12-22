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
# Quadratic evaluations with a skew address error

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan encodes polynomial messages using evaluations. The
two-moment inverse with skew perturbations of the evaluation site is derived here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.SkewJitterQuadraticSymbols

/-- **Mean and variance of a jittered quadratic symbol with an output-noise floor.**
Write $l,h>0$ for the left and right jump lengths. The address error takes values
$-l,h$ with respective weights $h/(l+h),l/(l+h)$. After evaluation add independent
zero-mean noise of variance $v$. Variance of the two-point conditional mean is the
product of its two probabilities times the square of its jump.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan uses evaluations to encode polynomial messages. This
two-moment observation with centered unequal address jumps is defined here. -/
noncomputable def sample (a b c l h v x : ℝ) :=
  let f := fun t ↦ a*t^2+b*t+c
  ((h*f (x-l)+l*f (x+h))/(l+h),v+l*h*((f (x+h)-f (x-l))/(l+h))^2)

/-- **Three keys identify a skew address error separately from additive output noise.**
Assume a nonzero quadratic coefficient, strictly positive unequal jump lengths and
a nonnegative variance floor. Competing positive jumps have a centered two-point law
as well. Agreement of the two measured moments at zero, one and minus one forces the
same polynomial, ordered jumps and noise floor. No individual displaced evaluation
is reported, and the centering condition fixes the two mixture weights.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan introduces polynomial evaluation words. The skew-jitter
inverse using three pairs of moments, rather than individual symbols, is proved here. -/
theorem identify (a b c l h v A B C L H V : ℝ) (active : a * (h - l) ≠ 0)
    (pos : 0 < l ∧ 0 < h ∧ 0 < L ∧ 0 < H) (floor : 0 ≤ v ∧ 0 ≤ V) :
    (∀ x∈[(0:ℝ),1,-1],sample a b c l h v x=sample A B C L H V x) ↔
      a=A ∧ b=B ∧ c=C ∧ l=L ∧ h=H ∧ v=V := by
  have quad := left_ne_zero_of_mul active
  obtain ⟨pl,ph,pL,pH⟩ := pos
  have form a b c l h v x (s : 0<l+h) : sample a b c l h v x=
      (a*x^2+b*x+c+a*l*h,v+l*h*(2*a*x+b+a*(h-l))^2) := by
    dsimp [sample]; ext <;> field_simp <;> ring
  constructor
  · intro obs; have t z (hz : z∈[(0:ℝ),1,-1]) := obs z hz
    simp_rw [form _ _ _ _ _ _ _ (add_pos pl ph),form _ _ _ _ _ _ _ (add_pos pL pH)] at t
    have u := Prod.mk.inj (t 0 (by simp)); have j := Prod.mk.inj (t 1 (by simp));
    have k := Prod.mk.inj (t (-1) (by simp))
    have aa : a=A := by linear_combination (j.1+k.1-2*u.1)/2
    have bb : b=B := by linear_combination (j.1-k.1)/2
    subst A; subst B
    have prod : l*h=L*H := by
      apply mul_right_cancel₀ (pow_ne_zero 2 quad); linear_combination (j.2+k.2-2*u.2)/8
    have gap : h-l=H-L := by
      apply mul_right_cancel₀ (mul_ne_zero (mul_pos pl ph).ne' (pow_ne_zero 2 quad))
      linear_combination (j.2-k.2)/8-a*(b+a*(H-L))*prod
    have eq : (l-L)*(l+H)=0 := by linear_combination prod-l*gap
    have ll := sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right (add_pos pl pH).ne')
    have hh : h=H := by linarith
    subst L; subst H; exact ⟨rfl,rfl,by linarith only [u.1],rfl,rfl,by linarith only [u.2]⟩
  · rintro ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ _ _; rfl

end MathlibExt.InformationTheory.SkewJitterQuadraticSymbols
