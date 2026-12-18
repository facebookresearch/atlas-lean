/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.UnitConjugationSquareZeroIdeal

/-!
# The actual quotient unit group acts on original square-zero ideal coefficients

Surjective native unit reduction supplies original unit lifts.
Their action is independent of the lift, so the actual quotient
unit group has a well-defined additive coefficient action on the original ideal.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR

namespace MathlibExt.SquareZeroBoundary

variable {R : Type uR} [Ring R] (I : Ideal R) [I.IsTwoSided]

/-- **The actual quotient unit acts through an original unit lift.**
Fix an arbitrary ring \(R\) and actual two-sided ideal \(I\) whose
original pairwise products vanish. All quotient units and coefficient
actions use native reduction and original ring unit representatives.

For original square-zero ideal products, surjective native reduction
provides a unit lift of \(q\in(R/I)^\times\). Its actual ideal conjugation
is the coefficient automorphism, independent of the chosen lift.

Source: derived here.
-/
def quotientUnitIdealAction
    (hI : ∀ a : R, a ∈ I → ∀ b : R, b ∈ I → a * b = 0)
    (q : (R ⧸ I)ˣ) : I ≃+ I :=
  unitIdealConjugation I (Classical.choose
    (idealUnitReduction_surjective I (fun a ha => hI a ha a ha) q))

/-- **The actual quotient-unit action retains every original unit representative.**
Fix an arbitrary ring \(R\) and actual two-sided ideal \(I\) whose
original pairwise products vanish. All quotient units and coefficient
actions use native reduction and original ring unit representatives.

For original \(u\in R^\times\), action of its native reduction is
exactly its original conjugation on \(I\), by independence of the actual lift.

Source: derived here.
-/
theorem quotientUnitIdealAction_reduction
    (hI : ∀ a : R, a ∈ I → ∀ b : R, b ∈ I → a * b = 0) (u : Rˣ) :
    quotientUnitIdealAction I hI (idealUnitReduction I u) = unitIdealConjugation I u := by
  apply unitIdealConjugation_equal_reduction I hI
  exact Classical.choose_spec
    (idealUnitReduction_surjective I (fun a ha => hI a ha a ha) (idealUnitReduction I u))

/-- **The actual quotient-unit action retains original noncommutative coefficient values.**
Fix an arbitrary ring \(R\) and actual two-sided ideal \(I\) whose
original pairwise products vanish. All quotient units and coefficient
actions use native reduction and original ring unit representatives.

For original \(u\) and \(a\in I\), the quotient-unit action value
is the original \((ua)u^{-1}\), with all actual ring factors and ideal membership retained.

Source: derived here.
-/
theorem quotientUnitIdealAction_value
    (hI : ∀ a : R, a ∈ I → ∀ b : R, b ∈ I → a * b = 0) (u : Rˣ) (a : I) :
    (quotientUnitIdealAction I hI (idealUnitReduction I u) a).val =
      (u.val * a.val) * u.inv := by
  rw [quotientUnitIdealAction_reduction]
  rfl

/-- **The original quotient unit identity acts trivially on actual ideal coefficients.**
Fix an arbitrary ring \(R\) and actual two-sided ideal \(I\) whose
original pairwise products vanish. All quotient units and coefficient
actions use native reduction and original ring unit representatives.

The native quotient identity is reduction of the original unit identity,
so its coefficient action returns every original element of \(I\).

Source: derived here.
-/
theorem quotientUnitIdealAction_one
    (hI : ∀ a : R, a ∈ I → ∀ b : R, b ∈ I → a * b = 0) :
    quotientUnitIdealAction I hI 1 = AddEquiv.refl I := by
  rw [← (idealUnitReduction I).map_one, quotientUnitIdealAction_reduction,
    unitIdealConjugation_one]

/-- **The actual quotient-unit action retains original multiplication order.**
Fix an arbitrary ring \(R\) and actual two-sided ideal \(I\) whose
original pairwise products vanish. All quotient units and coefficient
actions use native reduction and original ring unit representatives.

For original quotient units \(q,r\), action of \(qr\) is action of
\(r\) followed by \(q\), on the original additive ideal. Actual unit lifts
and lift independence prove the composition without a representation outcome premise.

Source: derived here.
-/
theorem quotientUnitIdealAction_mul
    (hI : ∀ a : R, a ∈ I → ∀ b : R, b ∈ I → a * b = 0)
    (q r : (R ⧸ I)ˣ) : quotientUnitIdealAction I hI (q * r) =
      (quotientUnitIdealAction I hI r).trans (quotientUnitIdealAction I hI q) := by
  obtain ⟨u, rfl⟩ := idealUnitReduction_surjective I (fun a ha => hI a ha a ha) q
  obtain ⟨v, rfl⟩ := idealUnitReduction_surjective I (fun a ha => hI a ha a ha) r
  rw [← map_mul, quotientUnitIdealAction_reduction, quotientUnitIdealAction_reduction,
    quotientUnitIdealAction_reduction, unitIdealConjugation_mul]

end MathlibExt.SquareZeroBoundary
