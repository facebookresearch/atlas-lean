/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.NativeKernelCokernelBridge
public import MathlibExt.Algebra.Homology.ProductActionCentralDefect

/-!
# Original action kernel-to-cokernel bridges form a native coefficient family

The native kernel inclusion and cokernel projection of the original
selected-defect identity-family give a natural coefficient bridge.
It retains both monoid actions and all original coefficient maps.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uM uN vV

namespace MathlibExt.KernelCokernelBridge

open CategoryTheory CategoryTheory.Limits MathlibExt.ProductActionScalar

variable {R : Type uR} [Ring R]
variable {M : Type uM} [Monoid M] {N : Type uN} [Monoid N]

local notation "C" => ModuleCat.{vV} R
local notation "P" => M × N

/-- **The original selected-defect kernel-to-cokernel bridges form a natural family.**
Fix a ring \(R\), monoids \(M,N\), and central \(z\in M\).
All objects and coefficients belong to the original category
\(\mathrm{Action}(\mathrm{ModuleCat}\,R)(M\times N)\).

For a ring \(R\), monoids \(M,N\), and central \(z\in M\), let \(D\) be the
native selected-defect identity-family of product actions. The original
\(\iota_D\pi_D:\ker D\to\operatorname{coker}D\) retains every coefficient square.

Source: derived here.
-/
def productActionBridgeFamily (z : M) (hz : ∀ m : M, z * m = m * z) :
    kernel (firstLoopActionDefectFamily z hz) ⟶ cokernel (firstLoopActionDefectFamily z hz) :=
  kernel.ι (firstLoopActionDefectFamily z hz) ≫ cokernel.π (firstLoopActionDefectFamily z hz)

/-- **The actual bridge family carries its original action coefficients.**
Fix a ring \(R\), monoids \(M,N\), and central \(z\in M\).
All objects and coefficients belong to the original category
\(\mathrm{Action}(\mathrm{ModuleCat}\,R)(M\times N)\).

For a native \(f:X\to Y\), the family naturality equation is
\(K(f)\beta_Y=\beta_XQ(f)\), using the original native parameter kernel and quotient functors.

Source: derived here.
-/
theorem productActionBridgeFamily_naturality (z : M)
    (hz : ∀ m : M, z * m = m * z) {X Y : Action C P} (f : X ⟶ Y) :
    (kernel (firstLoopActionDefectFamily z hz)).map f ≫
        (productActionBridgeFamily z hz).app Y =
      (productActionBridgeFamily z hz).app X ≫
        (cokernel (firstLoopActionDefectFamily z hz)).map f :=
  (productActionBridgeFamily z hz).naturality f

end MathlibExt.KernelCokernelBridge
