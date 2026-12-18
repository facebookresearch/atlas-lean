/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ModuleKernelCokernelBridgeQuotientCharts
public import MathlibExt.Algebra.Homology.ProductActionKernelCokernelModuleCharts

/-!
# The actual action bridge retains original module intersection and quotient charts

The native action kernel-to-cokernel morphism is carried to the original
module class map. Native kernel/cokernel isomorphisms then retain the
actual kernel/range intersection and quotient by their original sum.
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

/-- **The native action bridge keeps its original module class map.**
Fix a ring \(R\), monoids \(M,N\), an actual product action
\(X\), and central \(z\in M\). Write \(d_X=\rho_X(z,1)-1\) and
\(\beta_X=\iota_{d_X}\pi_{d_X}\); both original actions are retained.

For a product action \(X\), central selected loop \(z\), and actual defect \(d_X\),
the native kernel/cokernel module charts satisfy
\(\beta_{d_X}.\mathrm{hom}\,\chi_X=\kappa_X\,\beta_R\), with original kernel and quotient values.

Source: derived here.
-/
theorem productActionBridge_module_square (z : M) (hz : ∀ m : M, z * m = m * z)
    (X : Action C P) :
    (nativeBridge (firstLoopActionDefect z hz X)).hom ≫
        (productActionCokernelModuleChart z hz X).hom =
      (productActionKernelModuleChart z hz X).hom ≫
        ModuleCat.ofHom (moduleBridge (firstLoopActionDefect z hz X).hom.hom) := by
  change (kernel.ι (firstLoopActionDefect z hz X)).hom ≫
      (cokernel.π (firstLoopActionDefect z hz X)).hom ≫
        (productActionCokernelModuleChart z hz X).hom = _
  rw [productActionCokernelModuleChart_π]
  change (kernel.ι (firstLoopActionDefect z hz X)).hom ≫
      ModuleCat.ofHom (firstLoopActionDefect z hz X).hom.hom.range.mkQ =
    (productActionKernelModuleChart z hz X).hom ≫
      ModuleCat.ofHom (firstLoopActionDefect z hz X).hom.hom.ker.subtype ≫
        ModuleCat.ofHom (firstLoopActionDefect z hz X).hom.hom.range.mkQ
  rw [← Category.assoc, productActionKernelModuleChart_ι]

/-- **Every native action-bridge value is its original kernel carrier class.**
Fix a ring \(R\), monoids \(M,N\), an actual product action
\(X\), and central \(z\in M\). Write \(d_X=\rho_X(z,1)-1\) and
\(\beta_X=\iota_{d_X}\pi_{d_X}\); both original actions are retained.

For \(q\in(\ker d_X).V\), its quotient chart value is
\([ (\iota_{d_X}).\mathrm{hom}(q) ]\), in the actual module quotient by \(\operatorname{range}d_X\).

Source: derived here.
-/
theorem productActionBridge_value (z : M) (hz : ∀ m : M, z * m = m * z)
    (X : Action C P) (q : (kernel (firstLoopActionDefect z hz X)).V) :
    (productActionCokernelModuleChart z hz X).hom
        ((nativeBridge (firstLoopActionDefect z hz X)).hom q) =
      (firstLoopActionDefect z hz X).hom.hom.range.mkQ
        ((kernel.ι (firstLoopActionDefect z hz X)).hom q) := by
  exact productActionCokernelModuleChart_value z hz X
    ((kernel.ι (firstLoopActionDefect z hz X)).hom q)

/-- **The native action bridge is zero when its original module bridge is zero.**
Fix a ring \(R\), monoids \(M,N\), an actual product action
\(X\), and central \(z\in M\). Write \(d_X=\rho_X(z,1)-1\) and
\(\beta_X=\iota_{d_X}\pi_{d_X}\); both original actions are retained.

For the actual selected-defect \(d_X\), a proven original module equation
\(\beta_R=0\) gives \(\beta_{d_X}=0\), by the earned original kernel and quotient charts.
This is a coefficient consequence, not an assumed desired isomorphism.

Source: derived here.
-/
theorem productActionBridge_eq_zero_of_module (z : M)
    (hz : ∀ m : M, z * m = m * z) (X : Action C P)
    (h : moduleBridge (firstLoopActionDefect z hz X).hom.hom = 0) :
    nativeBridge (firstLoopActionDefect z hz X) = 0 := by
  apply Action.hom_ext
  apply (cancel_mono (productActionCokernelModuleChart z hz X).hom).mp
  simp only [productActionBridge_module_square, h, ModuleCat.ofHom_zero, comp_zero, zero_comp]

/-- **The native action bridge kernel has the original intersection chart.**
Fix a ring \(R\), monoids \(M,N\), an actual product action
\(X\), and central \(z\in M\). Write \(d_X=\rho_X(z,1)-1\) and
\(\beta_X=\iota_{d_X}\pi_{d_X}\); both original actions are retained.

For \(d_X\), native action forgetting and native kernel isomorphisms give
\((\ker\beta_{d_X}).V\simeq_R\ker d_X\cap\operatorname{range}d_X\).
All isomorphisms are earned from the actual original module bridge square.

Source: derived here.
-/
def productActionBridgeKernelIntersectionChart (z : M)
    (hz : ∀ m : M, z * m = m * z) (X : Action C P) :
    (kernel (nativeBridge (firstLoopActionDefect z hz X))).V ≅
      ModuleCat.of R ((firstLoopActionDefect z hz X).hom.hom.ker ⊓
        (firstLoopActionDefect z hz X).hom.hom.range) :=
  PreservesKernel.iso (Action.forget C P) (nativeBridge (firstLoopActionDefect z hz X)) ≪≫
    kernel.mapIso (nativeBridge (firstLoopActionDefect z hz X)).hom
      (ModuleCat.ofHom (moduleBridge (firstLoopActionDefect z hz X).hom.hom))
      (productActionKernelModuleChart z hz X) (productActionCokernelModuleChart z hz X)
      (productActionBridge_module_square z hz X) ≪≫
    ModuleCat.kernelIsoKer
      (ModuleCat.ofHom (moduleBridge (firstLoopActionDefect z hz X).hom.hom)) ≪≫
    (moduleBridgeKernelIntersectionEquiv (firstLoopActionDefect z hz X).hom.hom).toModuleIso

/-- **The native action bridge cokernel retains the original sum quotient.**
Fix a ring \(R\), monoids \(M,N\), an actual product action
\(X\), and central \(z\in M\). Write \(d_X=\rho_X(z,1)-1\) and
\(\beta_X=\iota_{d_X}\pi_{d_X}\); both original actions are retained.

The corresponding native cokernel chart gives
\((\operatorname{coker}\beta_{d_X}).V\simeq_R
X.V/(\operatorname{range}d_X+\ker d_X)\), with the original quotient module.

Source: derived here.
-/
def productActionBridgeCokernelSumChart (z : M)
    (hz : ∀ m : M, z * m = m * z) (X : Action C P) :
    (cokernel (nativeBridge (firstLoopActionDefect z hz X))).V ≅
      ModuleCat.of R (X.V ⧸ ((firstLoopActionDefect z hz X).hom.hom.range ⊔
        (firstLoopActionDefect z hz X).hom.hom.ker)) :=
  PreservesCokernel.iso (Action.forget C P) (nativeBridge (firstLoopActionDefect z hz X)) ≪≫
    cokernel.mapIso (nativeBridge (firstLoopActionDefect z hz X)).hom
      (ModuleCat.ofHom (moduleBridge (firstLoopActionDefect z hz X).hom.hom))
      (productActionKernelModuleChart z hz X) (productActionCokernelModuleChart z hz X)
      (productActionBridge_module_square z hz X) ≪≫
    ModuleCat.cokernelIsoRangeQuotient
      (ModuleCat.ofHom (moduleBridge (firstLoopActionDefect z hz X).hom.hom)) ≪≫
    (moduleBridgeCokernelSumChart (firstLoopActionDefect z hz X).hom.hom).toModuleIso

end MathlibExt.KernelCokernelBridge
