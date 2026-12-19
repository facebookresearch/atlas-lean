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
# Blind step calibration of quartic curvature readings

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan uses point values for polynomial messages. The two-scale
curvature measurements and their precise freedom are derived here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.QuarticCurvatureStepRatio

/-- **Centered second difference of a quartic at a hidden step.** Coefficients are
ordered from degree four down to the constant term. The center is $x$ and the sampled
points are $x-h,x,x+h$. No division by the step or its square is performed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan represents polynomial messages by evaluations. The
unnormalized centered readout is defined here. -/
def bend (a b c d e h x : ℝ) :=
  let f := fun z ↦ a*z^4+b*z^3+c*z^2+d*z+e
  f (x+h)-2*f x+f (x-h)

/-- **Four curvature readings recover the step magnitude and all nonaffine coefficients.**
Take the readings at centers zero, one, minus one with stride $h$, and at zero with
stride $2h$. The reference leading coefficient and stride are nonzero. A competing
quartic agrees precisely when its stride is $h$ or $-h$ and its three highest
coefficients coincide. Both affine tails are unrestricted. A cubic pair with distinct
positive strides shows why fourth curvature is needed for this design.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan defines evaluation codes for polynomial messages. The
blind four-reading calibration and cubic ambiguity are proved here. -/
theorem identify (a b c d e h A B C D E H : ℝ) (nonzero : a * h ≠ 0) :
    let same := fun a b c d e h A B C D E H ↦
      (∀ x∈[0,1,-1],bend a b c d e h x=bend A B C D E H x) ∧
        bend a b c d e (2*h) 0=bend A B C D E (2*H) 0
    (same a b c d e h A B C D E H ↔ a=A ∧ b=B ∧ c=C ∧ (h=H ∨ h= -H)) ∧
      same 0 4 8 0 0 1 0 1 2 0 0 2 := by
  intro same
  have form a b c d e h x : bend a b c d e h x=
      12*(a*h^2)*x^2+6*(b*h^2)*x+2*c*h^2+2*a*h^4 := by dsimp [bend]; ring
  have ns := right_ne_zero_of_mul nonzero; have na := left_ne_zero_of_mul nonzero
  constructor
  · constructor
    · rintro ⟨short,long⟩; have u := short 1 (by simp); have v := short (-1) (by simp)
      have z := short 0 (by simp); simp only [form] at u v z long
      have p : a*h^2=A*H^2 := by linear_combination (u+v-2*z)/24
      have q : b*h^2=B*H^2 := by linear_combination (u-v)/12
      have m : a*h^4=A*H^4 := by linear_combination (long-4*z)/24
      have sq : h^2=H^2 := by
        apply mul_left_cancel₀ (mul_ne_zero na (pow_ne_zero 2 ns)); linear_combination m-H^2*p
      have f : (h-H)*(h+H)=0 := by linear_combination sq
      have r : c*h^2=C*H^2 := by linear_combination z/2-m
      rw [← sq] at p q r
      exact ⟨mul_right_cancel₀ (pow_ne_zero 2 ns) p,mul_right_cancel₀ (pow_ne_zero 2 ns) q,
        mul_right_cancel₀ (pow_ne_zero 2 ns) r,
        (mul_eq_zero.mp f).imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left⟩
    · rintro ⟨rfl,rfl,rfl,eq⟩; rcases eq with rfl|eq
      · constructor <;> simp [form]
      · rw [eq]; constructor
        · intro x _; simp only [form]; ring
        · simp only [form]; ring
  · constructor
    · intro x _; simp only [form]; ring
    · norm_num [bend]

end MathlibExt.InformationTheory.QuarticCurvatureStepRatio
