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
# Cubic secant ratios at unknown stride

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan describes polynomial evaluation words. The local
secant-pair alignment and the four-versus-three calibration certificate are proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.ProjectiveCubicSecantStrides

/-- **Curvature and span of three adjacent cubic evaluations after common rescaling.**
Write the cubic as $a(x^3+bx^2+cx)+d$ with $a\ne0$. At center $x$ subtract the
left increment from the right increment, and also add the two increments. Removing
the same factor $2ah$ from these readings gives the pair below. The determinant test
for proportionality permits simultaneous zero readings without dividing by a symbol.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan encodes a polynomial by evaluations. The projective
finite-difference readout at a hidden step is defined here. -/
def scan (b c h x : ℝ) := (h*(3*x+b),3*x^2+2*b*x+c+h^2)

/-- **Four projective cubic secant pairs calibrate the stride; three need not.**
In both words the leading cubic coefficient is nonzero and absorbed into the gain;
$b,c$ denote quadratic and linear coefficients relative to that coefficient. Both
strides are positive. Compare by cross multiplication at centers zero, one, minus
one and two. Matching data force the same stride and both normalized coefficients,
with no requirement that any individual denominator or numerator be nonzero.
The explicit models on the first three centers show that omitting the fourth fails.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan defines polynomial evaluation words. The four-key
secant-ratio calibration and the three-key ambiguity are derived here. -/
theorem identify (b c h B C H : ℝ) (step : 0 < h ∧ 0 < H) :
    let same := fun b c h B C H x ↦ (scan b c h x).1*(scan B C H x).2=
      (scan B C H x).1*(scan b c h x).2
    ((∀ x∈[(0:ℝ),1,-1,2],same b c h B C H x) ↔ h=H ∧ b=B ∧ c=C) ∧
      (∀ x∈[(0:ℝ),1,-1],same 0 1 1 0 3 2 x) ∧ ¬same 0 1 1 0 3 2 2 := by
  intro same; constructor
  · constructor
    · intro obs; have z := obs 0 (by simp); have u := obs 1 (by simp)
      have v := obs (-1) (by simp); have t := obs 2 (by simp); dsimp [same,scan] at z u v t
      have e : h=H := by linear_combination (t-3*u+3*z-v)/54
      subst H
      have eq : b=B := by apply mul_left_cancel₀ step.1.ne'; linear_combination -(u+v-2*z)/6
      subst B
      have cEq : c=C := by apply mul_left_cancel₀ step.1.ne'; linear_combination -(u-v)/6
      exact ⟨rfl,rfl,cEq⟩
    · rintro ⟨rfl,rfl,rfl⟩ x _; rfl
  · constructor
    · intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl <;> norm_num [same,scan]
    · norm_num [same,scan]

end MathlibExt.InformationTheory.ProjectiveCubicSecantStrides
