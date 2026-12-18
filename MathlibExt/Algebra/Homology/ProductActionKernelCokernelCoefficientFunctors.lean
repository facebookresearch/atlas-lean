/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ProductActionCentralDefect

/-!
# Native action kernel and cokernel coefficient functors retain both actions

The selected central-loop defect is a natural identity-family of native product
actions. Its existing native kernel and cokernel functors are additive by their
actual inclusion and projection maps, preserving both original monoid actions.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uM uN vC

namespace MathlibExt.ProductActionScalar

open CategoryTheory CategoryTheory.Limits

variable {R : Type uR} [Ring R]
variable {M : Type uM} [Monoid M] {N : Type uN} [Monoid N]

local notation "C" => ModuleCat.{vC} R
local notation "P" => M × N

/-- **The native product-action kernel family is additive on actual coefficients.**
Let \(R\) be a ring, \(M,N\) monoids, and \(C=\mathrm{Mod}_R\) in an independent carrier universe.
The original objects are native \(M\times N\)-actions; the selected first loop is \((z,1)\), with
\(z\in M\) central.

For a ring \(R\), monoids \(M,N\), and central \(z\in M\), the native kernel
of the identity-family \(d_X=\rho_X(z,1)-1\) is an additive endofunctor of
\(\operatorname{Action}(\mathrm{Mod}_R,M\times N)\). Its actual kernel inclusion
earns addition, without assuming an induced assignment is additive.

Source: derived here.
-/
instance productActionKernelFamily_additive (z : M) (hz : ∀ m : M, z * m = m * z) :
    (kernel (firstLoopActionDefectFamily z hz) : Action C P ⥤ Action C P).Additive where
  map_add {X Y} f g := by
    apply (cancel_mono ((kernel.ι (firstLoopActionDefectFamily z hz)).app Y)).mp
    rw [(kernel.ι (firstLoopActionDefectFamily z hz)).naturality (f + g), Preadditive.add_comp,
      (kernel.ι (firstLoopActionDefectFamily z hz)).naturality f,
      (kernel.ι (firstLoopActionDefectFamily z hz)).naturality g, Preadditive.comp_add]

/-- **The native product-action cokernel family is additive on original coefficients.**
Let \(R\) be a ring, \(M,N\) monoids, and \(C=\mathrm{Mod}_R\) in an independent carrier universe.
The original objects are native \(M\times N\)-actions; the selected first loop is \((z,1)\), with
\(z\in M\) central.

For the same independent \(R,M,N,z\), the native cokernel identity-family
is additive on actual product-action coefficient maps. Its original epic
projection earns the law, retaining both actions and no flatness or expected-isomorphism premise.

Source: derived here.
-/
instance productActionCokernelFamily_additive (z : M) (hz : ∀ m : M, z * m = m * z) :
    (cokernel (firstLoopActionDefectFamily z hz) : Action C P ⥤ Action C P).Additive where
  map_add {X Y} f g := by
    apply (cancel_epi ((cokernel.π (firstLoopActionDefectFamily z hz)).app X)).mp
    rw [← (cokernel.π (firstLoopActionDefectFamily z hz)).naturality (f + g), Preadditive.comp_add,
      ← (cokernel.π (firstLoopActionDefectFamily z hz)).naturality f,
      ← (cokernel.π (firstLoopActionDefectFamily z hz)).naturality g, Preadditive.add_comp]

end MathlibExt.ProductActionScalar
