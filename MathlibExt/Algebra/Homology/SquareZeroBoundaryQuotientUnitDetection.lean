/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.SquareZeroNaturalBoundaryInvisibleIdeal
public import MathlibExt.RingTheory.SquareZeroIdealInvisibleUnitKernel
public import MathlibExt.Algebra.Homology.NaturalBoundaryQuotientRangeUnits

/-!
# Original square-zero boundary quotients detect actual coefficient units and action isomorphisms

The actual selected-defect square-zero equation computes the native
invisible ideal square. Its original quotient units lift to actual
endomorphism units, and the existing boundary-image ring keeps the precise observation scope.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC

namespace MathlibExt.SquareZeroBoundary

open CategoryTheory CategoryTheory.Limits MathlibExt.BoundaryObservation

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [Abelian C]

/-- **The original quotient unit is an actual endomorphism unit for a square-zero defect.**
Fix an original abelian category \(C\), actual natural identity
coefficient family \(D\), and object \(X\). The selected square-zero
equation is on the original \(D_X\), with native boundary ideal and quotient retained.

For original \(D,X\) with \(D_X^2=0\), an original \(f\in\mathrm{End}(X)\)
is a unit exactly when its actual invisible-ideal quotient class is a unit.
The invisible ideal's square-zero condition is computed from the actual defect.

Source: derived here.
-/
theorem squareZero_boundary_unit_iff_quotient_unit (D : 𝟭 C ⟶ 𝟭 C) (X : C)
    (hd : D.app X ≫ D.app X = 0) (f : End X) :
    IsUnit f ↔ IsUnit (Ideal.Quotient.mk (boundaryInvisibleIdeal D X) f) :=
  isUnit_iff_quotient_isUnit_of_squareZeroElements (boundaryInvisibleIdeal D X)
    (fun a ha => squareZero_boundaryInvisible_product D X hd ⟨a, ha⟩ ⟨a, ha⟩) f

/-- **The actual boundary quotient detects original native coefficient isomorphisms.**
Fix an original abelian category \(C\), actual natural identity
coefficient family \(D\), and object \(X\). The selected square-zero
equation is on the original \(D_X\), with native boundary ideal and quotient retained.

The same original data give \(\mathrm{IsIso}(f.\mathrm{asHom})\) exactly
when the actual quotient class is a unit, by the native End unit/isomorphism theorem.

Source: derived here.
-/
theorem squareZero_boundary_isIso_iff_quotient_unit (D : 𝟭 C ⟶ 𝟭 C) (X : C)
    (hd : D.app X ≫ D.app X = 0) (f : End X) :
    IsIso f.asHom ↔ IsUnit (Ideal.Quotient.mk (boundaryInvisibleIdeal D X) f) :=
  (CategoryTheory.isUnit_iff_isIso f).symm.trans
    (squareZero_boundary_unit_iff_quotient_unit D X hd f)

/-- **Original units are detected in the actual boundary-image subring.**
Fix an original abelian category \(C\), actual natural identity
coefficient family \(D\), and object \(X\). The selected square-zero
equation is on the original \(D_X\), with native boundary ideal and quotient retained.

For the same square-zero defect, \(f\) is a unit exactly when its original
quotient class maps to a unit of \(\mathrm{range}(\Omega_D)\).
The target is the actual image subring, with no ambient inverse-closure assertion.

Source: derived here.
-/
theorem squareZero_boundary_unit_iff_image_unit (D : 𝟭 C ⟶ 𝟭 C) (X : C)
    (hd : D.app X ≫ D.app X = 0) (f : End X) :
    IsUnit f ↔ IsUnit (boundaryQuotientRangeIso D X
      (Ideal.Quotient.mk (boundaryInvisibleIdeal D X) f)) :=
  (squareZero_boundary_unit_iff_quotient_unit D X hd f).trans
    (boundaryQuotient_unit_iff_range_unit D X _)

/-- **Actual native boundary-unit reduction is surjective.**
Fix an original abelian category \(C\), actual natural identity
coefficient family \(D\), and object \(X\). The selected square-zero
equation is on the original \(D_X\), with native boundary ideal and quotient retained.

Every unit of the original invisible-ideal quotient is the reduction of
an actual original endomorphism unit, by the computed square-zero invisible ideal.

Source: derived here.
-/
theorem squareZero_boundaryUnitReduction_surjective (D : 𝟭 C ⟶ 𝟭 C) (X : C)
    (hd : D.app X ≫ D.app X = 0) :
    Function.Surjective (idealUnitReduction (boundaryInvisibleIdeal D X)) :=
  idealUnitReduction_surjective (boundaryInvisibleIdeal D X)
    (fun a ha => squareZero_boundaryInvisible_product D X hd ⟨a, ha⟩ ⟨a, ha⟩)

/-- **The original invisible-unit kernel is its actual additive coefficient ideal.**
Fix an original abelian category \(C\), actual natural identity
coefficient family \(D\), and object \(X\). The selected square-zero
equation is on the original \(D_X\), with native boundary ideal and quotient retained.

For the computed square-zero \(I_D\), the native group equivalence sends
\(a\mapsto1+a\), with inverse \(u\mapsto u-1\). Original action
endomorphisms and ideal values remain.

Source: derived here.
-/
def squareZero_boundaryInvisibleUnitsEquiv (D : 𝟭 C ⟶ 𝟭 C) (X : C)
    (hd : D.app X ≫ D.app X = 0) :
    Multiplicative (boundaryInvisibleIdeal D X) ≃*
      (idealUnitReduction (boundaryInvisibleIdeal D X)).ker :=
  squareZeroIdealKernelUnitsEquiv (boundaryInvisibleIdeal D X)
    (fun a ha b hb => squareZero_boundaryInvisible_product D X hd ⟨a, ha⟩ ⟨b, hb⟩)

end MathlibExt.SquareZeroBoundary
