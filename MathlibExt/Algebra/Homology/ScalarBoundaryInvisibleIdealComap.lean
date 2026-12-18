/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ScalarBoundaryEndRingTransport

/-!
# Actual faithful scalar restriction transports and reflects the original invisible ideal

The two actual scalar boundary ring maps are injective. Their
observation square proves exact comap equality for the original
invisible ideals, without tensor exactness or a desired-result hypothesis.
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

/-- **Actual scalar kernel transport retains original endomorphism equality.**
Fix arbitrary rings \(R,S\), \(\phi:R\to S\), monoids \(M,N\), central \(z\),
and original product action \(X\) over \(S\). Write \(H=H_\phi\),
\(\Omega_S,\Omega_R\) for the actual boundary observations, and \(I_S,I_R\) for their kernel ideals.

The native scalar restriction is faithful, and the original kernel
comparison is an earned isomorphism. Hence the actual \(T_K\) is injective.
No fullness or flatness assumption is introduced.

Source: derived here.
-/
theorem scalarKernelEndRingMap_injective (φ : R →+* S) (z : M)
    (hz : ∀ m : M, z * m = m * z) (X : Action CS P) :
    Function.Injective (scalarKernelEndRingMap φ z hz X) :=
  (isoEndRingEquiv (scalarNaturalKernelIso φ z hz X)).injective.comp
    (additiveFunctorEndRingMap_injective (scalarActionRestriction φ)
      (kernel (firstLoopActionDefect z hz X)))

/-- **Actual scalar quotient transport retains original endomorphism equality.**
Fix arbitrary rings \(R,S\), \(\phi:R\to S\), monoids \(M,N\), central \(z\),
and original product action \(X\) over \(S\). Write \(H=H_\phi\),
\(\Omega_S,\Omega_R\) for the actual boundary observations, and \(I_S,I_R\) for their kernel ideals.

The same actual faithful restriction and earned quotient isomorphism
make the original \(T_Q\) injective, retaining actual quotient coefficient values.

Source: derived here.
-/
theorem scalarCokernelEndRingMap_injective (φ : R →+* S) (z : M)
    (hz : ∀ m : M, z * m = m * z) (X : Action CS P) :
    Function.Injective (scalarCokernelEndRingMap φ z hz X) :=
  (isoEndRingEquiv (scalarNaturalCokernelIso φ z hz X)).injective.comp
    (additiveFunctorEndRingMap_injective (scalarActionRestriction φ)
      (cokernel (firstLoopActionDefect z hz X)))

/-- **The original boundary-pair rings have their actual scalar transport.**
Fix arbitrary rings \(R,S\), \(\phi:R\to S\), monoids \(M,N\), central \(z\),
and original product action \(X\) over \(S\). Write \(H=H_\phi\),
\(\Omega_S,\Omega_R\) for the actual boundary observations, and \(I_S,I_R\) for their kernel ideals.

The native product ring map \(T_{K,Q}\) sends the original pair
\((a,b)\) to \((T_K(a),T_Q(b))\), retaining actual scalar coefficient and boundary objects.

Source: derived here.
-/
def scalarBoundaryPairRingMap (φ : R →+* S) (z : M) (hz : ∀ m : M, z * m = m * z)
    (X : Action CS P) :
    End (kernel (firstLoopActionDefect z hz X)) × End (cokernel (firstLoopActionDefect z hz X)) →+*
      End (kernel (firstLoopActionDefect z hz ((scalarActionRestriction φ).obj X))) ×
        End (cokernel (firstLoopActionDefect z hz ((scalarActionRestriction φ).obj X))) :=
  (scalarKernelEndRingMap φ z hz X).prodMap (scalarCokernelEndRingMap φ z hz X)

/-- **The actual scalar boundary-pair transport is injective.**
Fix arbitrary rings \(R,S\), \(\phi:R\to S\), monoids \(M,N\), central \(z\),
and original product action \(X\) over \(S\). Write \(H=H_\phi\),
\(\Omega_S,\Omega_R\) for the actual boundary observations, and \(I_S,I_R\) for their kernel ideals.

Equality of the transported original kernel and quotient endomorphisms
implies equality in each original ring, by the two earned faithful scalar transports.

Source: derived here.
-/
theorem scalarBoundaryPairRingMap_injective (φ : R →+* S) (z : M)
    (hz : ∀ m : M, z * m = m * z) (X : Action CS P) :
    Function.Injective (scalarBoundaryPairRingMap φ z hz X) := by
  intro a b h
  apply Prod.ext
  · exact scalarKernelEndRingMap_injective φ z hz X (congrArg Prod.fst h)
  · exact scalarCokernelEndRingMap_injective φ z hz X (congrArg Prod.snd h)

/-- **Actual scalar restriction retains the original boundary-observation square.**
Fix arbitrary rings \(R,S\), \(\phi:R\to S\), monoids \(M,N\), central \(z\),
and original product action \(X\) over \(S\). Write \(H=H_\phi\),
\(\Omega_S,\Omega_R\) for the actual boundary observations, and \(I_S,I_R\) for their kernel ideals.

For original \(f\in\mathrm{End}(X)\), one has
\(T_{K,Q}(\Omega_S(f))=\Omega_R(H(f))\), with both original native boundary coefficients retained.

Source: derived here.
-/
theorem scalarBoundary_observation_square (φ : R →+* S) (z : M)
    (hz : ∀ m : M, z * m = m * z) (X : Action CS P) (f : End X) :
    scalarBoundaryPairRingMap φ z hz X
      (boundaryEndRepresentation (firstLoopActionDefectFamily z hz) X f) =
      boundaryEndRepresentation (firstLoopActionDefectFamily z hz)
        ((scalarActionRestriction φ).obj X)
        (additiveFunctorEndRingMap (scalarActionRestriction φ) X f) := by
  apply Prod.ext
  · exact scalarKernelEndRingMap_observation φ z hz X f
  · exact scalarCokernelEndRingMap_observation φ z hz X f

/-- **The original invisible ideal is exactly the comap of the actual scalar-target ideal.**
Fix arbitrary rings \(R,S\), \(\phi:R\to S\), monoids \(M,N\), central \(z\),
and original product action \(X\) over \(S\). Write \(H=H_\phi\),
\(\Omega_S,\Omega_R\) for the actual boundary observations, and \(I_S,I_R\) for their kernel ideals.

The actual native equation is \(H_{\mathrm{End}}^{-1}(I_R)=I_S\).
The observation square and faithful boundary transport prove both directions, without an
invisibility outcome or an expected-isomorphism assumption.

Source: derived here.
-/
theorem scalarInvisibleIdeal_comap (φ : R →+* S) (z : M)
    (hz : ∀ m : M, z * m = m * z) (X : Action CS P) :
    (boundaryInvisibleIdeal (firstLoopActionDefectFamily z hz)
      ((scalarActionRestriction φ).obj X)).comap
        (additiveFunctorEndRingMap (scalarActionRestriction φ) X) =
      boundaryInvisibleIdeal (firstLoopActionDefectFamily z hz) X := by
  apply Ideal.ext
  intro f
  change boundaryEndRepresentation (firstLoopActionDefectFamily z hz)
    ((scalarActionRestriction φ).obj X)
    (additiveFunctorEndRingMap (scalarActionRestriction φ) X f) = 0 ↔
      boundaryEndRepresentation (firstLoopActionDefectFamily z hz) X f = 0
  rw [← scalarBoundary_observation_square]
  constructor
  · intro h
    apply scalarBoundaryPairRingMap_injective φ z hz X
    simpa only [map_zero] using h
  · intro h
    rw [h, map_zero]

end MathlibExt.ScalarBoundaryObservation
