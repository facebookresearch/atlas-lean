/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.SquareZeroIdealInvisibleUnitKernel
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Original unit reduction identifies the actual quotient of the original unit group

Surjective native unit reduction gives the original group quotient
by its actual invisible-unit kernel. The native first group
isomorphism theorem retains original unit representatives.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR

namespace MathlibExt.SquareZeroBoundary

variable {R : Type uR} [Ring R] (I : Ideal R) [I.IsTwoSided]

/-- **The original unit-group quotient is the actual quotient-ring unit group.**
Fix an arbitrary ring \(R\), actual two-sided ideal \(I\), and original
unit groups. The kernel and quotient are native group constructions;
all unit values and inverse representatives remain original ring elements.

For the displayed actual square-zero ideal-element condition, native
unit reduction is surjective. Thus the native first group isomorphism theorem gives
\(R^\times/\ker(\mathrm{Units}(R)\to\mathrm{Units}(R/I))\simeq(R/I)^\times\).

Source: derived here.
-/
def squareZeroIdealUnitGroupQuotientEquiv
    (hI : ∀ a : R, a ∈ I → a * a = 0) :
    (Rˣ ⧸ (idealUnitReduction I).ker) ≃* (R ⧸ I)ˣ :=
  QuotientGroup.quotientKerEquivOfSurjective (idealUnitReduction I)
    (idealUnitReduction_surjective I hI)

/-- **The actual group quotient retains each original unit reduction.**
Fix an arbitrary ring \(R\), actual two-sided ideal \(I\), and original
unit groups. The kernel and quotient are native group constructions;
all unit values and inverse representatives remain original ring elements.

For an original \(u\in R^\times\), the native quotient equivalence sends
its group class to the actual ideal quotient unit reduction of \(u\).

Source: derived here.
-/
theorem squareZeroIdealUnitGroupQuotientEquiv_value
    (hI : ∀ a : R, a ∈ I → a * a = 0) (u : Rˣ) :
    squareZeroIdealUnitGroupQuotientEquiv I hI (QuotientGroup.mk u) = idealUnitReduction I u := rfl

end MathlibExt.SquareZeroBoundary
