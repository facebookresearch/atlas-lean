/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ScalarBoundaryInvisibleIdealComap

/-!
# Actual scalar restriction embeds the original invisible-quotient observation ring

The exact comap equality gives the native quotient ring map.
Its injectivity is earned from the same original ideal equality,
with actual representatives and boundary observations retained.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uS uM uN vV

namespace MathlibExt.ScalarBoundaryObservation

open CategoryTheory CategoryTheory.Limits MathlibExt.ProductActionScalar
open MathlibExt.BoundaryObservation

variable {R : Type uR} [Ring R] {S : Type uS} [Ring S]
variable {M : Type uM} [Monoid M] {N : Type uN} [Monoid N]

local notation "CS" => ModuleCat.{vV} S
local notation "P" => M × N

/-- **The original invisible quotient has its actual native scalar ring map.**
Fix arbitrary rings \(R,S\), \(\phi:R\to S\), monoids \(M,N\), central \(z\),
and original product action \(X\) over \(S\). Write \(H=H_\phi\),
\(I_S,I_R\) for the actual invisible ideals, and \(\overline H\) for the native quotient transport.

The native ideal quotient map sends \([f]\mapsto[H(f)]\), from
\(\mathrm{End}(X)/I_S\) to \(\mathrm{End}(HX)/I_R\).
The required ideal inclusion is earned from the original scalar comap equality.

Source: derived here.
-/
def scalarBoundaryQuotientRingMap (φ : R →+* S) (z : M)
    (hz : ∀ m : M, z * m = m * z) (X : Action CS P) :
    (End X ⧸ boundaryInvisibleIdeal (firstLoopActionDefectFamily z hz) X) →+*
      (End ((scalarActionRestriction φ).obj X) ⧸
        boundaryInvisibleIdeal (firstLoopActionDefectFamily z hz)
          ((scalarActionRestriction φ).obj X)) :=
  Ideal.quotientMap (boundaryInvisibleIdeal (firstLoopActionDefectFamily z hz)
    ((scalarActionRestriction φ).obj X))
    (additiveFunctorEndRingMap (scalarActionRestriction φ) X)
    (by rw [scalarInvisibleIdeal_comap]; exact le_rfl)

/-- **Actual scalar quotient transport retains original representatives.**
Fix arbitrary rings \(R,S\), \(\phi:R\to S\), monoids \(M,N\), central \(z\),
and original product action \(X\) over \(S\). Write \(H=H_\phi\),
\(I_S,I_R\) for the actual invisible ideals, and \(\overline H\) for the native quotient transport.

For original \(f\), the native value is \(\overline H([f])=[H(f)]\),
with its original action endomorphism and both invisible-ideal quotient classes retained.

Source: derived here.
-/
theorem scalarBoundaryQuotientRingMap_mk (φ : R →+* S) (z : M)
    (hz : ∀ m : M, z * m = m * z) (X : Action CS P) (f : End X) :
    scalarBoundaryQuotientRingMap φ z hz X
      (Ideal.Quotient.mk (boundaryInvisibleIdeal (firstLoopActionDefectFamily z hz) X) f) =
      Ideal.Quotient.mk (boundaryInvisibleIdeal (firstLoopActionDefectFamily z hz)
        ((scalarActionRestriction φ).obj X))
        (additiveFunctorEndRingMap (scalarActionRestriction φ) X f) :=
  Ideal.quotientMap_mk

/-- **The actual scalar quotient ring transport is injective.**
Fix arbitrary rings \(R,S\), \(\phi:R\to S\), monoids \(M,N\), central \(z\),
and original product action \(X\) over \(S\). Write \(H=H_\phi\),
\(I_S,I_R\) for the actual invisible ideals, and \(\overline H\) for the native quotient transport.

The original native ideal comap equality proves injectivity of
\(\overline H\), without fullness, flatness or a desired-result premise.

Source: derived here.
-/
theorem scalarBoundaryQuotientRingMap_injective (φ : R →+* S) (z : M)
    (hz : ∀ m : M, z * m = m * z) (X : Action CS P) :
    Function.Injective (scalarBoundaryQuotientRingMap φ z hz X) :=
  Ideal.quotientMap_injective' (by rw [scalarInvisibleIdeal_comap]; exact le_rfl)

/-- **Actual scalar quotient transport detects the original zero class.**
Fix arbitrary rings \(R,S\), \(\phi:R\to S\), monoids \(M,N\), central \(z\),
and original product action \(X\) over \(S\). Write \(H=H_\phi\),
\(I_S,I_R\) for the actual invisible ideals, and \(\overline H\) for the native quotient transport.

For an original \(q\in\mathrm{End}(X)/I_S\), one has
\(\overline H(q)=0\iff q=0\), by the earned native injectivity and map-zero law.

Source: derived here.
-/
theorem scalarBoundaryQuotientRingMap_zero_iff (φ : R →+* S) (z : M)
    (hz : ∀ m : M, z * m = m * z) (X : Action CS P)
    (q : End X ⧸ boundaryInvisibleIdeal (firstLoopActionDefectFamily z hz) X) :
    scalarBoundaryQuotientRingMap φ z hz X q = 0 ↔ q = 0 := by
  constructor
  · intro h
    apply scalarBoundaryQuotientRingMap_injective φ z hz X
    simpa only [map_zero] using h
  · rintro rfl
    exact map_zero _

/-- **The actual quotient transport retains the original boundary-observation diagram.**
Fix arbitrary rings \(R,S\), \(\phi:R\to S\), monoids \(M,N\), central \(z\),
and original product action \(X\) over \(S\). Write \(H=H_\phi\),
\(I_S,I_R\) for the actual invisible ideals, and \(\overline H\) for the native quotient transport.

For the same original \(q\), applying the scalar boundary-pair transport
after the source quotient observation equals the target observation after \(\overline H\).
Both observed endomorphism pairs and the original quotient class are retained.

Source: derived here.
-/
theorem scalarBoundaryQuotientRingMap_observation (φ : R →+* S) (z : M)
    (hz : ∀ m : M, z * m = m * z) (X : Action CS P)
    (q : End X ⧸ boundaryInvisibleIdeal (firstLoopActionDefectFamily z hz) X) :
    scalarBoundaryPairRingMap φ z hz X
      (boundaryQuotientRepresentation (firstLoopActionDefectFamily z hz) X q) =
      boundaryQuotientRepresentation (firstLoopActionDefectFamily z hz)
        ((scalarActionRestriction φ).obj X) (scalarBoundaryQuotientRingMap φ z hz X q) := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [boundaryQuotientRepresentation_mk, scalarBoundaryQuotientRingMap_mk,
    boundaryQuotientRepresentation_mk]
  exact scalarBoundary_observation_square φ z hz X f

end MathlibExt.ScalarBoundaryObservation
