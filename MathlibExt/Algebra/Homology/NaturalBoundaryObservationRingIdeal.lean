/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.NaturalCokernelBoundaryEndRepresentation
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# The actual boundary pair has a native invisible ideal and faithful quotient observation

The native kernel and cokernel ring representations form an actual
pair observation. Its native kernel is a two-sided ideal; the native
quotient-by-kernel representation is injective and retains original representatives.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC

namespace MathlibExt.BoundaryObservation

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [HasKernels C] [HasCokernels C]

/-- **The original boundary pair is an actual ring representation.**
Fix a preadditive category \(C\) with native kernels and cokernels,
an actual natural coefficient family \(D:\mathrm{Id}_C\to\mathrm{Id}_C\),
and an original object \(X\). Write \(d=D_X\), with its original
native kernel \(K_d\), cokernel \(Q_d\), inclusion and projection.
Write \(\Omega_D(f)=(K(f),Q(f))\) and \(I_D=\ker\Omega_D\) for
the actual boundary observation and its original invisible ideal.

For original \(f\in\mathrm{End}(X)\), the native map is
\(\Omega_D(f)=(K(f),Q(f))\). Both boundary objects and actual End multiplication are retained.

Source: derived here.
-/
def boundaryEndRepresentation (D : 𝟭 C ⟶ 𝟭 C) (X : C) :
    End X →+* End (kernel (D.app X)) × End (cokernel (D.app X)) :=
  (kernelBoundaryEndRepresentation D X).prod (cokernelBoundaryEndRepresentation D X)

/-- **The invisible original endomorphisms form the native kernel ideal.**
Fix a preadditive category \(C\) with native kernels and cokernels,
an actual natural coefficient family \(D:\mathrm{Id}_C\to\mathrm{Id}_C\),
and an original object \(X\). Write \(d=D_X\), with its original
native kernel \(K_d\), cokernel \(Q_d\), inclusion and projection.
Write \(\Omega_D(f)=(K(f),Q(f))\) and \(I_D=\ker\Omega_D\) for
the actual boundary observation and its original invisible ideal.

Define \(I_D=\ker\Omega_D\subset\mathrm{End}(X)\). This actual native ideal
retains original endomorphisms, rather than replacing them by scalar support data.

Source: derived here.
-/
def boundaryInvisibleIdeal (D : 𝟭 C ⟶ 𝟭 C) (X : C) : Ideal (End X) :=
  RingHom.ker (boundaryEndRepresentation D X)

/-- **The original invisible ideal is two-sided even for a noncommutative endomorphism ring.**
Fix a preadditive category \(C\) with native kernels and cokernels,
an actual natural coefficient family \(D:\mathrm{Id}_C\to\mathrm{Id}_C\),
and an original object \(X\). Write \(d=D_X\), with its original
native kernel \(K_d\), cokernel \(Q_d\), inclusion and projection.
Write \(\Omega_D(f)=(K(f),Q(f))\) and \(I_D=\ker\Omega_D\) for
the actual boundary observation and its original invisible ideal.

The actual \(I_D\) is a native ring-homomorphism kernel, so it is two-sided
without any commutativity assumption on \(\mathrm{End}(X)\) or the original scalar ring.

Source: derived here.
-/
instance boundaryInvisibleIdeal_isTwoSided (D : 𝟭 C ⟶ 𝟭 C) (X : C) :
    (boundaryInvisibleIdeal D X).IsTwoSided := inferInstanceAs
  (RingHom.ker (boundaryEndRepresentation D X)).IsTwoSided

/-- **Native ideal membership is exactly actual boundary-endomorphism invisibility.**
Fix a preadditive category \(C\) with native kernels and cokernels,
an actual natural coefficient family \(D:\mathrm{Id}_C\to\mathrm{Id}_C\),
and an original object \(X\). Write \(d=D_X\), with its original
native kernel \(K_d\), cokernel \(Q_d\), inclusion and projection.
Write \(\Omega_D(f)=(K(f),Q(f))\) and \(I_D=\ker\Omega_D\) for
the actual boundary observation and its original invisible ideal.

For original \(f\), one has \(f\in I_D\) if and only if
\(K(f)=0\) and \(Q(f)=0\), on the original native kernel and quotient objects.

Source: derived here.
-/
theorem mem_boundaryInvisibleIdeal_iff (D : 𝟭 C ⟶ 𝟭 C) (X : C) (f : End X) :
    f ∈ boundaryInvisibleIdeal D X ↔
      kernelBoundaryEnd D X f = 0 ∧ cokernelBoundaryEnd D X f = 0 := by
  change boundaryEndRepresentation D X f = 0 ↔ _
  exact Prod.mk.inj_iff

/-- **The native quotient by the invisible ideal is faithfully observed at the boundary pair.**
Fix a preadditive category \(C\) with native kernels and cokernels,
an actual natural coefficient family \(D:\mathrm{Id}_C\to\mathrm{Id}_C\),
and an original object \(X\). Write \(d=D_X\), with its original
native kernel \(K_d\), cokernel \(Q_d\), inclusion and projection.
Write \(\Omega_D(f)=(K(f),Q(f))\) and \(I_D=\ker\Omega_D\) for
the actual boundary observation and its original invisible ideal.

The actual quotient map \(\overline\Omega_D:\mathrm{End}(X)/I_D\to
\mathrm{End}(K_d)\times\mathrm{End}(Q_d)\) is the native RingHom.kerLift.
Its injectivity is earned by the actual kernel quotient, with no expected-isomorphism premise.

Source: derived here.
-/
def boundaryQuotientRepresentation (D : 𝟭 C ⟶ 𝟭 C) (X : C) :
    (End X ⧸ boundaryInvisibleIdeal D X) →+*
      End (kernel (D.app X)) × End (cokernel (D.app X)) :=
  RingHom.kerLift (boundaryEndRepresentation D X)

/-- **The actual quotient observation retains original representatives.**
Fix a preadditive category \(C\) with native kernels and cokernels,
an actual natural coefficient family \(D:\mathrm{Id}_C\to\mathrm{Id}_C\),
and an original object \(X\). Write \(d=D_X\), with its original
native kernel \(K_d\), cokernel \(Q_d\), inclusion and projection.
Write \(\Omega_D(f)=(K(f),Q(f))\) and \(I_D=\ker\Omega_D\) for
the actual boundary observation and its original invisible ideal.

For original \(f\), one has \(\overline\Omega_D([f])=\Omega_D(f)\),
with the original native kernel/cokernel maps and quotient class retained.

Source: derived here.
-/
theorem boundaryQuotientRepresentation_mk (D : 𝟭 C ⟶ 𝟭 C) (X : C) (f : End X) :
    boundaryQuotientRepresentation D X (Ideal.Quotient.mk (boundaryInvisibleIdeal D X) f) =
      boundaryEndRepresentation D X f := RingHom.kerLift_mk _ _

/-- **The actual boundary quotient observation is injective.**
Fix a preadditive category \(C\) with native kernels and cokernels,
an actual natural coefficient family \(D:\mathrm{Id}_C\to\mathrm{Id}_C\),
and an original object \(X\). Write \(d=D_X\), with its original
native kernel \(K_d\), cokernel \(Q_d\), inclusion and projection.
Write \(\Omega_D(f)=(K(f),Q(f))\) and \(I_D=\ker\Omega_D\) for
the actual boundary observation and its original invisible ideal.

The native quotient by the exact invisible ideal detects equality of
original boundary observations, by the native kerLift injectivity theorem.

Source: derived here.
-/
theorem boundaryQuotientRepresentation_injective (D : 𝟭 C ⟶ 𝟭 C) (X : C) :
    Function.Injective (boundaryQuotientRepresentation D X) := RingHom.kerLift_injective _

/-- **Equal original boundary observations differ by an actual invisible endomorphism.**
Fix a preadditive category \(C\) with native kernels and cokernels,
an actual natural coefficient family \(D:\mathrm{Id}_C\to\mathrm{Id}_C\),
and an original object \(X\). Write \(d=D_X\), with its original
native kernel \(K_d\), cokernel \(Q_d\), inclusion and projection.
Write \(\Omega_D(f)=(K(f),Q(f))\) and \(I_D=\ker\Omega_D\) for
the actual boundary observation and its original invisible ideal.

For original \(f,g\), \(f-g\in I_D\) if and only if
\(\Omega_D(f)=\Omega_D(g)\), by the native ring-homomorphism kernel difference theorem.

Source: derived here.
-/
theorem boundary_observation_eq_iff_difference (D : 𝟭 C ⟶ 𝟭 C) (X : C) (f g : End X) :
    boundaryEndRepresentation D X f = boundaryEndRepresentation D X g ↔
      f - g ∈ boundaryInvisibleIdeal D X :=
  (RingHom.sub_mem_ker_iff (boundaryEndRepresentation D X)).symm

end MathlibExt.BoundaryObservation
