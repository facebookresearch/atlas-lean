/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.SquareZeroIdealQuotientUnitLifting
public import Mathlib.Algebra.Group.Units.Hom

/-!
# The actual native unit reduction is surjective through square-zero ideal elements

The original quotient ring map gives its native group map on units.
Original quotient representatives and the earned unit lifting theorem
prove surjectivity and characterize the actual reduction kernel.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR

namespace MathlibExt.SquareZeroBoundary

variable {R : Type uR} [Ring R] (I : Ideal R) [I.IsTwoSided]

/-- **The original ideal quotient has its actual native group map on units.**
Fix an arbitrary ring \(R\), an actual two-sided ideal \(I\), and
its native quotient. Original unit values and differences remain
elements of \(R\), with no commutativity or expected-unit premise.

The native unit reduction sends each original \(u\in R^\times\) to
its quotient unit, retaining its actual original value and inverse.

Source: derived here.
-/
def idealUnitReduction : Rˣ →* (R ⧸ I)ˣ := Units.map (Ideal.Quotient.mk I).toMonoidHom

/-- **Actual unit reduction is surjective through square-zero ideal elements.**
Fix an arbitrary ring \(R\), an actual two-sided ideal \(I\), and
its native quotient. Original unit values and differences remain
elements of \(R\), with no commutativity or expected-unit premise.

For any original quotient unit, choose an original representative of its value.
The proven unit lifting theorem makes it a unit in \(R\), whose native reduction is the given unit.

Source: derived here.
-/
theorem idealUnitReduction_surjective (hI : ∀ a : R, a ∈ I → a * a = 0) :
    Function.Surjective (idealUnitReduction I) := by
  intro v
  obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (v.val : R ⧸ I)
  have hu : IsUnit (Ideal.Quotient.mk I f) := hf.symm ▸ (show IsUnit v.val from ⟨v, rfl⟩)
  obtain ⟨u, hu⟩ := isUnit_of_quotient_isUnit_of_squareZeroElements I hI f hu
  refine ⟨u, ?_⟩
  apply Units.ext
  change Ideal.Quotient.mk I u.val = v.val
  rw [hu, hf]

/-- **The actual unit reduction kernel is the original invisible unit difference.**
Fix an arbitrary ring \(R\), an actual two-sided ideal \(I\), and
its native quotient. Original unit values and differences remain
elements of \(R\), with no commutativity or expected-unit premise.

An original \(u\in R^\times\) reduces to identity exactly when
\(u-1\in I\), by the actual native quotient map and original difference.

Source: derived here.
-/
theorem idealUnitReduction_one_iff (u : Rˣ) : idealUnitReduction I u = 1 ↔ u.val - 1 ∈ I := by
  constructor
  · intro h
    have hv := congrArg Units.val h
    change Ideal.Quotient.mk I u.val = 1 at hv
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_sub, map_one, hv, sub_self]
  · intro h
    have hz := Ideal.Quotient.eq_zero_iff_mem.mpr h
    rw [map_sub, map_one, sub_eq_zero] at hz
    apply Units.ext
    exact hz

end MathlibExt.SquareZeroBoundary
