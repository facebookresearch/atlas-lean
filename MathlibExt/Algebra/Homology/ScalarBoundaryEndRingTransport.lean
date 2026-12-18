/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.AdditiveEndRingAndIsoTransport
public import MathlibExt.Algebra.Homology.ScalarNaturalBoundaryCoefficientNaturality
public import MathlibExt.Algebra.Homology.ProductActionBoundaryObservationRing

/-!
# Actual scalar restriction transports both original boundary endomorphism rings

Native mapEnd and the earned scalar kernel/cokernel isomorphisms
give actual ring transports. Their coefficient equations retain
the original natural boundary observations over both rings.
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

/-- **Actual scalar restriction transports original kernel endomorphisms as a ring map.**
Fix arbitrary rings \(R,S\), \(\phi:R\to S\), monoids \(M,N\),
central \(z\in M\), and an original product action \(X\) over \(S\).
Write \(H=H_\phi\), with earned scalar boundary isomorphisms \(\kappa_X,\chi_X\).

The native map \(H.\mathrm{mapEnd}\), followed by original conjugation
along \(\kappa_X\), gives \(T_K:\mathrm{End}(K_S)\to\mathrm{End}(K_R)\).
It retains the actual scalar-restricted coefficient and kernel objects.

Source: derived here.
-/
def scalarKernelEndRingMap (φ : R →+* S) (z : M) (hz : ∀ m : M, z * m = m * z)
    (X : Action CS P) : End (kernel (firstLoopActionDefect z hz X)) →+*
      End (kernel (firstLoopActionDefect z hz ((scalarActionRestriction φ).obj X))) :=
  (isoEndRingEquiv (scalarNaturalKernelIso φ z hz X)).toRingHom.comp
    (additiveFunctorEndRingMap (scalarActionRestriction φ) (kernel (firstLoopActionDefect z hz X)))

/-- **Actual scalar restriction transports original quotient endomorphisms as a ring map.**
Fix arbitrary rings \(R,S\), \(\phi:R\to S\), monoids \(M,N\),
central \(z\in M\), and an original product action \(X\) over \(S\).
Write \(H=H_\phi\), with earned scalar boundary isomorphisms \(\kappa_X,\chi_X\).

The same actual native construction along \(\chi_X\) gives
\(T_Q:\mathrm{End}(Q_S)\to\mathrm{End}(Q_R)\), retaining original quotient representatives.

Source: derived here.
-/
def scalarCokernelEndRingMap (φ : R →+* S) (z : M) (hz : ∀ m : M, z * m = m * z)
    (X : Action CS P) : End (cokernel (firstLoopActionDefect z hz X)) →+*
      End (cokernel (firstLoopActionDefect z hz ((scalarActionRestriction φ).obj X))) :=
  (isoEndRingEquiv (scalarNaturalCokernelIso φ z hz X)).toRingHom.comp
    (additiveFunctorEndRingMap (scalarActionRestriction φ)
      (cokernel (firstLoopActionDefect z hz X)))

/-- **The original kernel ring transport preserves the actual kernel observation.**
Fix arbitrary rings \(R,S\), \(\phi:R\to S\), monoids \(M,N\),
central \(z\in M\), and an original product action \(X\) over \(S\).
Write \(H=H_\phi\), with earned scalar boundary isomorphisms \(\kappa_X,\chi_X\).

For original \(f\in\mathrm{End}(X)\), one has
\(T_K(K_S(f))=K_R(H(f))\), by the earned scalar kernel coefficient square.
Both native kernel choices and the original action endomorphism are retained.

Source: derived here.
-/
theorem scalarKernelEndRingMap_observation (φ : R →+* S) (z : M)
    (hz : ∀ m : M, z * m = m * z) (X : Action CS P) (f : End X) :
    scalarKernelEndRingMap φ z hz X
      (kernelBoundaryEnd (firstLoopActionDefectFamily z hz) X f) =
      kernelBoundaryEnd (firstLoopActionDefectFamily z hz) ((scalarActionRestriction φ).obj X)
        (additiveFunctorEndRingMap (scalarActionRestriction φ) X f) := by
  apply (End.homEquiv).injective
  apply (cancel_epi (scalarNaturalKernelIso φ z hz X).hom).mp
  have h := scalarNaturalKernelIso_naturality φ z hz f.asHom
  simpa [scalarKernelEndRingMap, isoEndRingEquiv, Iso.homCongr,
    additiveFunctorEndRingMap, kernelBoundaryEnd, Category.assoc] using h.symm

/-- **The original quotient ring transport preserves the actual quotient observation.**
Fix arbitrary rings \(R,S\), \(\phi:R\to S\), monoids \(M,N\),
central \(z\in M\), and an original product action \(X\) over \(S\).
Write \(H=H_\phi\), with earned scalar boundary isomorphisms \(\kappa_X,\chi_X\).

For the same original \(f\), one has \(T_Q(Q_S(f))=Q_R(H(f))\),
by the actual scalar quotient coefficient square and original native projection equations.

Source: derived here.
-/
theorem scalarCokernelEndRingMap_observation (φ : R →+* S) (z : M)
    (hz : ∀ m : M, z * m = m * z) (X : Action CS P) (f : End X) :
    scalarCokernelEndRingMap φ z hz X
      (cokernelBoundaryEnd (firstLoopActionDefectFamily z hz) X f) =
      cokernelBoundaryEnd (firstLoopActionDefectFamily z hz) ((scalarActionRestriction φ).obj X)
        (additiveFunctorEndRingMap (scalarActionRestriction φ) X f) := by
  apply (End.homEquiv).injective
  apply (cancel_epi (scalarNaturalCokernelIso φ z hz X).hom).mp
  have h := scalarNaturalCokernelIso_naturality φ z hz f.asHom
  simpa [scalarCokernelEndRingMap, isoEndRingEquiv, Iso.homCongr,
    additiveFunctorEndRingMap, cokernelBoundaryEnd, Category.assoc] using h.symm

end MathlibExt.ScalarBoundaryObservation
