/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.NaturalBoundaryObservationRingIdeal

/-!
# The actual invisible quotient is the original boundary-image ring

The native first ring isomorphism theorem identifies the exact
invisible quotient with the actual image subring of boundary observations.
Unit detection uses that image subring and retains original quotient representatives.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC

namespace MathlibExt.BoundaryObservation

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [HasKernels C] [HasCokernels C]

/-- **The original invisible quotient is the actual boundary-image ring.**
Fix a preadditive category \(C\) with native kernels and cokernels,
an actual natural coefficient family \(D:\mathrm{Id}_C\to\mathrm{Id}_C\),
and an original object \(X\). Write \(d=D_X\), with its original
native kernel \(K_d\), cokernel \(Q_d\), inclusion and projection.
Write \(\Omega_D(f)=(K(f),Q(f))\) and \(I_D=\ker\Omega_D\) for
the actual boundary observation and its original invisible ideal.

The native first isomorphism theorem gives
\(\mathrm{End}(X)/I_D\simeq\mathrm{range}(\Omega_D)\).
This is an earned ring isomorphism for the actual observation, with no commutativity premise.

Source: derived here.
-/
def boundaryQuotientRangeIso (D : 𝟭 C ⟶ 𝟭 C) (X : C) :
    (End X ⧸ boundaryInvisibleIdeal D X) ≃+* (boundaryEndRepresentation D X).range :=
  RingHom.quotientKerEquivRange (boundaryEndRepresentation D X)

/-- **Actual quotient units are detected in the actual boundary-image subring.**
Fix a preadditive category \(C\) with native kernels and cokernels,
an actual natural coefficient family \(D:\mathrm{Id}_C\to\mathrm{Id}_C\),
and an original object \(X\). Write \(d=D_X\), with its original
native kernel \(K_d\), cokernel \(Q_d\), inclusion and projection.
Write \(\Omega_D(f)=(K(f),Q(f))\) and \(I_D=\ker\Omega_D\) for
the actual boundary observation and its original invisible ideal.

For an original quotient class \(q\), it is a unit exactly when its
native image under the earned ring isomorphism is a unit of \(\mathrm{range}(\Omega_D)\).
No inverse-closure assertion in the larger boundary-pair ring is made.

Source: derived here.
-/
theorem boundaryQuotient_unit_iff_range_unit (D : 𝟭 C ⟶ 𝟭 C) (X : C)
    (q : End X ⧸ boundaryInvisibleIdeal D X) :
    IsUnit q ↔ IsUnit (boundaryQuotientRangeIso D X q) := by
  constructor
  · intro h
    exact h.map (boundaryQuotientRangeIso D X).toMonoidHom
  · intro h
    have hi := h.map (boundaryQuotientRangeIso D X).symm.toMonoidHom
    simpa only [RingEquiv.symm_apply_apply] using hi

/-- **An original quotient class is zero exactly for its actual invisible representative.**
Fix a preadditive category \(C\) with native kernels and cokernels,
an actual natural coefficient family \(D:\mathrm{Id}_C\to\mathrm{Id}_C\),
and an original object \(X\). Write \(d=D_X\), with its original
native kernel \(K_d\), cokernel \(Q_d\), inclusion and projection.
Write \(\Omega_D(f)=(K(f),Q(f))\) and \(I_D=\ker\Omega_D\) for
the actual boundary observation and its original invisible ideal.

For original \(f\), the exact equivalence is \([f]=0\iff f\in I_D\),
using the native ideal quotient and actual boundary observation kernel.

Source: derived here.
-/
theorem boundaryQuotient_mk_zero_iff (D : 𝟭 C ⟶ 𝟭 C) (X : C) (f : End X) :
    Ideal.Quotient.mk (boundaryInvisibleIdeal D X) f = 0 ↔ f ∈ boundaryInvisibleIdeal D X :=
  Ideal.Quotient.eq_zero_iff_mem

/-- **Original equal boundary observations have exactly equal invisible-quotient classes.**
Fix a preadditive category \(C\) with native kernels and cokernels,
an actual natural coefficient family \(D:\mathrm{Id}_C\to\mathrm{Id}_C\),
and an original object \(X\). Write \(d=D_X\), with its original
native kernel \(K_d\), cokernel \(Q_d\), inclusion and projection.
Write \(\Omega_D(f)=(K(f),Q(f))\) and \(I_D=\ker\Omega_D\) for
the actual boundary observation and its original invisible ideal.

For original \(f,g\), one has \(\Omega_D(f)=\Omega_D(g)\) exactly when
their actual quotient classes agree. The native quotient observer is
injective and retains both values.

Source: derived here.
-/
theorem boundary_observation_eq_iff_quotient_eq (D : 𝟭 C ⟶ 𝟭 C) (X : C) (f g : End X) :
    boundaryEndRepresentation D X f = boundaryEndRepresentation D X g ↔
      Ideal.Quotient.mk (boundaryInvisibleIdeal D X) f =
        Ideal.Quotient.mk (boundaryInvisibleIdeal D X) g := by
  constructor
  · intro h
    apply boundaryQuotientRepresentation_injective D X
    simpa only [boundaryQuotientRepresentation_mk] using h
  · intro h
    have hs := congrArg (boundaryQuotientRepresentation D X) h
    simpa only [boundaryQuotientRepresentation_mk] using hs

end MathlibExt.BoundaryObservation
