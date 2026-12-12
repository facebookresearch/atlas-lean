/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Genera
public import MathlibExt.NumberTheory.Padics.HilbertSymbol.OddFormula
import Mathlib.Tactic

@[expose] public section

namespace MetaMathlibExt

private lemma seven_matrix {R : Type*} [CommRing R] (u : R) (hu : 7 * u = 1) :
    ∃ a b c d : R, a * d - b * c = 1 ∧ ∀ x y : R,
      (a*x+b*y)^2 + 82*(c*x+d*y)^2 = 2*x^2+41*y^2 := by
  refine ⟨4*u, -41*u, u, 2*u, ?_, ?_⟩
  · linear_combination (7*u+1) * hu
  · intro x y; linear_combination (2*x^2+41*y^2)*(7*u+1)*hu

private instance genusPairPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

private lemma at_seven : ∃ a b c d : ℤ_[7], a*d-b*c=1 ∧ ∀ x y : ℤ_[7],
    (a*x+b*y)^2 + 82*(c*x+d*y)^2 = 2*x^2+41*y^2 := by
  have hsq : IsSquare (2 : ℤ_[7]) := PadicInt.isSquare_of_isSquare_toZMod (by decide)
    (by rw [map_ofNat]; decide) (by rw [map_ofNat]; exact ⟨3, by decide⟩)
  obtain ⟨z, hz⟩ := hsq
  have hu : IsUnit (2 : ℤ_[7]) := PadicInt.isUnit_iff.mpr
    (PadicInt.norm_natCast_eq_one_iff.mpr (by decide : Nat.Coprime 7 2))
  rw [hz, IsUnit.mul_iff] at hu
  obtain ⟨w, hw⟩ := hu.1.exists_right_inv
  refine ⟨z, 0, 0, w, by simpa using hw, ?_⟩
  intro x y
  linear_combination -x^2*hz + 41*y^2*(w^2*hz + (z*w+1)*hw)

/-- **A single genus contains two different integral classes of discriminant −328.**
The forms $x^2+82y^2$ and $2x^2+41y^2$ are properly isometric over $\mathbb Q$ and over every
$\mathbb Z_p$, but not over $\mathbb Z$. The rational determinant-one substitution also works over
every $\mathbb Z_p$ except at seven, where a square root of two gives a diagonal substitution. The
second form cannot represent one over the integers, so even allowing determinant minus one does not
identify them.

Source: Brian Conrad, *Class groups for imaginary quadratic fields*, Math 248A, §1, p. 2,
<https://math.stanford.edu/~conrad/248APage/handouts/picgroup.pdf#page=2>. The comparison over
ℚ and ℤ is posed as an exercise in the last paragraph of §1. The local integral isometries
are derived here. -/
theorem minus328_genus_pair :
    BinaryQuadraticForm.ratDisc (1, 0, 82) = -328 ∧
    BinaryQuadraticForm.ratDisc (2, 0, 41) = -328 ∧
    BinaryQuadraticForm.RatProperlyEquivalent (1, 0, 82) (2, 0, 41) ∧
    (∀ (p : ℕ) [Fact p.Prime], ∃ a b c d : ℤ_[p], a*d-b*c=1 ∧ ∀ x y : ℤ_[p],
      (a*x+b*y)^2+82*(c*x+d*y)^2=2*x^2+41*y^2) ∧
    ¬ ∃ a b c d : ℤ, (a*d-b*c).natAbs=1 ∧ ∀ x y : ℤ,
      2*(a*x+b*y)^2+41*(c*x+d*y)^2=x^2+82*y^2 := by
  refine ⟨by norm_num [BinaryQuadraticForm.ratDisc, discrim],
    by norm_num [BinaryQuadraticForm.ratDisc, discrim], ?_, ?_, ?_⟩
  · exact ⟨4/7, -41/7, 1/7, 2/7, by norm_num, by norm_num [BinaryQuadraticForm.ratSubst]⟩
  · intro p hp
    by_cases h : p = 7
    · subst p
      exact at_seven
    · have hu : IsUnit (7 : ℤ_[p]) := PadicInt.isUnit_iff.mpr <|
        PadicInt.norm_natCast_eq_one_iff.mpr ((Nat.coprime_primes hp.out (by decide)).mpr h)
      obtain ⟨u, hu⟩ := hu.exists_right_inv
      exact seven_matrix u hu
  · rintro ⟨a, b, c, d, -, h⟩
    have e := h 1 0
    simp only [mul_one, mul_zero, add_zero, one_pow, zero_pow (by decide : 2 ≠ 0)] at e
    have hc : c ^ 2 = 0 := by nlinarith [sq_nonneg a, sq_nonneg c]
    omega

end MetaMathlibExt
