/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.NativeKernelCokernelBridge
public import MathlibExt.Algebra.Homology.ProductActionScalarKernelCokernelIsomorphisms

/-!
# Actual exact scalar restriction carries original action bridges and their kernels and quotients

The existing native scalar kernel/cokernel isomorphisms commute with
the original bridge. Exact native scalar restriction then transports
the bridge kernel and cokernel through actual native isomorphisms.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uS uM uN vV

namespace MathlibExt.KernelCokernelBridge

open CategoryTheory CategoryTheory.Limits MathlibExt.ProductActionScalar

variable {R : Type uR} [Ring R] {S : Type uS} [Ring S]
variable {M : Type uM} [Monoid M] {N : Type uN} [Monoid N]

local notation "P" => M × N
local notation "CS" => ModuleCat.{vV} S

/-- **Exact scalar restriction retains the original native bridge square.**
Fix rings \(R,S\), \(\phi:R\to S\), monoids \(M,N\), central
\(z\in M\), and an actual product action \(X\) over \(S\).
Write \(H_\phi\) for exact native scalar restriction and \(d_X=\rho_X(z,1)-1\).

For \(\phi:R\to S\), central \(z\), and \(X\), the actual scalar maps satisfy
\(\kappa_X\beta_{H_\phi(d_X)}=H_\phi(\beta_{d_X})\chi_X\), where
\(\kappa_X,\chi_X\) are the earned native scalar kernel and quotient isomorphisms.

Source: derived here.
-/
theorem scalarActionBridge_square (φ : R →+* S) (z : M)
    (hz : ∀ m : M, z * m = m * z) (X : Action CS P) :
    (scalarActionKernelIso φ z hz X).hom ≫
        nativeBridge ((scalarActionRestriction φ).map (firstLoopActionDefect z hz X)) =
      (scalarActionRestriction φ).map (nativeBridge (firstLoopActionDefect z hz X)) ≫
        (scalarActionCokernelIso φ z hz X).hom := by
  change (scalarActionKernelIso φ z hz X).hom ≫
      kernel.ι ((scalarActionRestriction φ).map (firstLoopActionDefect z hz X)) ≫
        cokernel.π ((scalarActionRestriction φ).map (firstLoopActionDefect z hz X)) = _
  rw [← scalarActionCokernelIso_π, ← Category.assoc, scalarActionKernelIso_ι,
    Category.assoc, ← Functor.map_comp] <;> rfl

/-- **The original bridge kernel is retained by actual exact scalar restriction.**
Fix rings \(R,S\), \(\phi:R\to S\), monoids \(M,N\), central
\(z\in M\), and an actual product action \(X\) over \(S\).
Write \(H_\phi\) for exact native scalar restriction and \(d_X=\rho_X(z,1)-1\).

For the same \(\phi,z,X\), the actual native isomorphism is
\(H_\phi(\ker\beta_{d_X})\simeq\ker\beta_{H_\phi(d_X)}\).
Both isomorphism steps are earned: scalar exactness and the original bridge coefficient square.

Source: derived here.
-/
def scalarActionBridgeKernelIso (φ : R →+* S) (z : M)
    (hz : ∀ m : M, z * m = m * z) (X : Action CS P) :
    (scalarActionRestriction φ).obj (kernel (nativeBridge (firstLoopActionDefect z hz X))) ≅
      kernel (nativeBridge ((scalarActionRestriction φ).map (firstLoopActionDefect z hz X))) := by
  letI := scalarActionRestriction_preservesKernel φ (nativeBridge (firstLoopActionDefect z hz X))
  exact PreservesKernel.iso (scalarActionRestriction φ)
    (nativeBridge (firstLoopActionDefect z hz X)) ≪≫
    kernel.mapIso ((scalarActionRestriction φ).map (nativeBridge (firstLoopActionDefect z hz X)))
      (nativeBridge ((scalarActionRestriction φ).map (firstLoopActionDefect z hz X)))
      (scalarActionKernelIso φ z hz X) (scalarActionCokernelIso φ z hz X)
      (scalarActionBridge_square φ z hz X).symm

/-- **The original bridge cokernel sum-quotient survives actual scalar restriction.**
Fix rings \(R,S\), \(\phi:R\to S\), monoids \(M,N\), central
\(z\in M\), and an actual product action \(X\) over \(S\).
Write \(H_\phi\) for exact native scalar restriction and \(d_X=\rho_X(z,1)-1\).

The same earned square gives
\(H_\phi(\operatorname{coker}\beta_{d_X})\simeq
\operatorname{coker}\beta_{H_\phi(d_X)}\), with all original action coefficient maps retained.

Source: derived here.
-/
def scalarActionBridgeCokernelIso (φ : R →+* S) (z : M)
    (hz : ∀ m : M, z * m = m * z) (X : Action CS P) :
    (scalarActionRestriction φ).obj (cokernel (nativeBridge (firstLoopActionDefect z hz X))) ≅
      cokernel (nativeBridge ((scalarActionRestriction φ).map (firstLoopActionDefect z hz X))) := by
  letI := scalarActionRestriction_preservesCokernel φ (nativeBridge (firstLoopActionDefect z hz X))
  exact PreservesCokernel.iso (scalarActionRestriction φ)
    (nativeBridge (firstLoopActionDefect z hz X)) ≪≫
    cokernel.mapIso ((scalarActionRestriction φ).map (nativeBridge (firstLoopActionDefect z hz X)))
      (nativeBridge ((scalarActionRestriction φ).map (firstLoopActionDefect z hz X)))
      (scalarActionKernelIso φ z hz X) (scalarActionCokernelIso φ z hz X)
      (scalarActionBridge_square φ z hz X).symm

end MathlibExt.KernelCokernelBridge
