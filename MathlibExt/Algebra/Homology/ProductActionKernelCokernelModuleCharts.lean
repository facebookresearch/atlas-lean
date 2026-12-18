/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ProductActionCentralDefect

/-!
# Native product-action kernels and cokernels retain original module values

Native action forgetful functors identify the existing action kernel
and cokernel with their original module subobject and quotient. Their
actual second-monoid coefficient values are retained by these charts.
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

/-- **The native action kernel has the original module-kernel chart.**
Let \(R\) be a ring, \(M,N\) monoids, and \(C=\mathrm{Mod}_R\) in an independent carrier universe.
The original objects are native \(M\times N\)-actions; the selected first loop is \((z,1)\), with
\(z\in M\) central.

For \(R,M,N,X,z,h_z\), native action forgetting and the native ModuleCat
kernel give \((\ker d_X).V\simeq_R\ker(d_X.\mathrm{hom})\), with the actual
original module carrier in its independent universe.

Source: derived here.
-/
def productActionKernelModuleChart (z : M) (hz : ∀ m : M, z * m = m * z)
    (X : Action C P) :
    (kernel (firstLoopActionDefect z hz X)).V ≅
      ModuleCat.of R (firstLoopActionDefect z hz X).hom.hom.ker :=
  PreservesKernel.iso (Action.forget C P) (firstLoopActionDefect z hz X) ≪≫
    ModuleCat.kernelIsoKer (firstLoopActionDefect z hz X).hom

/-- **The native action-kernel chart retains the original inclusion.**
Let \(R\) be a ring, \(M,N\) monoids, and \(C=\mathrm{Mod}_R\) in an independent carrier universe.
The original objects are native \(M\times N\)-actions; the selected first loop is \((z,1)\), with
\(z\in M\) central.

Writing \(\kappa_X\) for the preceding chart, the actual module equation is
\(\kappa_X\iota_{\ker d_X}=(\iota_{d_X}).\mathrm{hom}\).

Source: derived here.
-/
theorem productActionKernelModuleChart_ι (z : M) (hz : ∀ m : M, z * m = m * z)
    (X : Action C P) :
    (productActionKernelModuleChart z hz X).hom ≫
      ModuleCat.ofHom (firstLoopActionDefect z hz X).hom.hom.ker.subtype =
        (kernel.ι (firstLoopActionDefect z hz X)).hom := by
  simp only [productActionKernelModuleChart, Iso.trans_hom, Category.assoc,
    ModuleCat.kernelIsoKer_hom_ker_subtype, PreservesKernel.iso_hom, kernelComparison_comp_ι]

/-- **The original kernel element is unchanged by the module chart.**
Let \(R\) be a ring, \(M,N\) monoids, and \(C=\mathrm{Mod}_R\) in an independent carrier universe.
The original objects are native \(M\times N\)-actions; the selected first loop is \((z,1)\), with
\(z\in M\) central.

For \(q\in(\ker d_X).V\), the original carrier of \(\kappa_X(q)\) is exactly
\((\iota_{d_X}).\mathrm{hom}(q)\in X.V\), with its actual kernel witness.

Source: derived here.
-/
theorem productActionKernelModuleChart_value (z : M) (hz : ∀ m : M, z * m = m * z)
    (X : Action C P) (q : (kernel (firstLoopActionDefect z hz X)).V) :
    ((productActionKernelModuleChart z hz X).hom q : X.V) =
      (kernel.ι (firstLoopActionDefect z hz X)).hom q :=
  congrArg (fun f : (kernel (firstLoopActionDefect z hz X)).V ⟶ X.V => f q)
    (productActionKernelModuleChart_ι z hz X)

/-- **The inverse action-kernel chart keeps every original module kernel element.**
Let \(R\) be a ring, \(M,N\) monoids, and \(C=\mathrm{Mod}_R\) in an independent carrier universe.
The original objects are native \(M\times N\)-actions; the selected first loop is \((z,1)\), with
\(z\in M\) central.

For \(q\in\ker(d_X.\mathrm{hom})\), the native action kernel element
\(\kappa_X^{-1}(q)\) has original inclusion value exactly \(q\in X.V\).

Source: derived here.
-/
theorem productActionKernelModuleChart_inverse_value (z : M)
    (hz : ∀ m : M, z * m = m * z) (X : Action C P)
    (q : (firstLoopActionDefect z hz X).hom.hom.ker) :
    (kernel.ι (firstLoopActionDefect z hz X)).hom
      ((productActionKernelModuleChart z hz X).inv q) = (q : X.V) := by
  rw [← productActionKernelModuleChart_value]
  have h := congrArg (fun f : ModuleCat.of R (firstLoopActionDefect z hz X).hom.hom.ker ⟶
    ModuleCat.of R (firstLoopActionDefect z hz X).hom.hom.ker => f q)
      (productActionKernelModuleChart z hz X).inv_hom_id
  exact congrArg Subtype.val h

/-- **The second monoid acts on the native kernel through the original coefficient value.**
Let \(R\) be a ring, \(M,N\) monoids, and \(C=\mathrm{Mod}_R\) in an independent carrier universe.
The original objects are native \(M\times N\)-actions; the selected first loop is \((z,1)\), with
\(z\in M\) central.

For \(n\in N\) and \(q\in(\ker d_X).V\), the actual kernel action by \((1,n)\)
has chart carrier \(\rho_X(1,n)((\iota_{d_X}).\mathrm{hom}(q))\).
The whole second action is retained without constructing a second operator kernel.

Source: derived here.
-/
theorem productActionKernel_second_value (z : M) (hz : ∀ m : M, z * m = m * z)
    (X : Action C P) (n : N) (q : (kernel (firstLoopActionDefect z hz X)).V) :
    ((productActionKernelModuleChart z hz X).hom
      (((kernel (firstLoopActionDefect z hz X)).ρ (1, n)).asHom q) : X.V) =
        (X.ρ (1, n)).asHom ((kernel.ι (firstLoopActionDefect z hz X)).hom q) := by
  rw [productActionKernelModuleChart_value]
  exact congrArg (fun f : (kernel (firstLoopActionDefect z hz X)).V ⟶ X.V => f q)
    ((kernel.ι (firstLoopActionDefect z hz X)).comm (1, n))

/-- **The native product-action cokernel has the original module quotient chart.**
Let \(R\) be a ring, \(M,N\) monoids, and \(C=\mathrm{Mod}_R\) in an independent carrier universe.
The original objects are native \(M\times N\)-actions; the selected first loop is \((z,1)\), with
\(z\in M\) central.

For \(X,z,h_z\), native forgetting and the ModuleCat quotient chart give
\((\operatorname{coker}d_X).V\simeq_R X.V/\operatorname{range}(d_X.\mathrm{hom})\).
The quotient is the actual original module quotient, not a replacement model.

Source: derived here.
-/
def productActionCokernelModuleChart (z : M) (hz : ∀ m : M, z * m = m * z)
    (X : Action C P) :
    (cokernel (firstLoopActionDefect z hz X)).V ≅
      ModuleCat.of R (X.V ⧸ (firstLoopActionDefect z hz X).hom.hom.range) :=
  PreservesCokernel.iso (Action.forget C P) (firstLoopActionDefect z hz X) ≪≫
    ModuleCat.cokernelIsoRangeQuotient (firstLoopActionDefect z hz X).hom

/-- **The actual product-action quotient projection retains the original module class map.**
Let \(R\) be a ring, \(M,N\) monoids, and \(C=\mathrm{Mod}_R\) in an independent carrier universe.
The original objects are native \(M\times N\)-actions; the selected first loop is \((z,1)\), with
\(z\in M\) central.

Writing \(\chi_X\) for the preceding chart, the module equation is
\((\pi_{d_X}).\mathrm{hom}\chi_X=\operatorname{mkQ}_{\operatorname{range}d_X}\).

Source: derived here.
-/
theorem productActionCokernelModuleChart_π (z : M) (hz : ∀ m : M, z * m = m * z)
    (X : Action C P) :
    (cokernel.π (firstLoopActionDefect z hz X)).hom ≫
        (productActionCokernelModuleChart z hz X).hom =
      ModuleCat.ofHom (firstLoopActionDefect z hz X).hom.hom.range.mkQ := by
  simp only [productActionCokernelModuleChart, Iso.trans_hom, ← Category.assoc,
    PreservesCokernel.π_iso_hom, ModuleCat.cokernel_π_cokernelIsoRangeQuotient_hom]

/-- **The module quotient chart reads every original native action class.**
Let \(R\) be a ring, \(M,N\) monoids, and \(C=\mathrm{Mod}_R\) in an independent carrier universe.
The original objects are native \(M\times N\)-actions; the selected first loop is \((z,1)\), with
\(z\in M\) central.

For \(q\in X.V\), the actual projection has chart value
\(\chi_X((\pi_{d_X}).\mathrm{hom}(q))=[q]\), in the original quotient by the defect range.

Source: derived here.
-/
theorem productActionCokernelModuleChart_value (z : M) (hz : ∀ m : M, z * m = m * z)
    (X : Action C P) (q : X.V) :
    (productActionCokernelModuleChart z hz X).hom
      ((cokernel.π (firstLoopActionDefect z hz X)).hom q) =
        (firstLoopActionDefect z hz X).hom.hom.range.mkQ q :=
  congrArg (fun f : X.V ⟶ ModuleCat.of R
    (X.V ⧸ (firstLoopActionDefect z hz X).hom.hom.range) => f q)
    (productActionCokernelModuleChart_π z hz X)

/-- **The second monoid keeps its original action on each quotient representative.**
Let \(R\) be a ring, \(M,N\) monoids, and \(C=\mathrm{Mod}_R\) in an independent carrier universe.
The original objects are native \(M\times N\)-actions; the selected first loop is \((z,1)\), with
\(z\in M\) central.

For \(n\in N\) and an original class \([q]\), the actual cokernel action by \((1,n)\)
has chart value \([\rho_X(1,n)(q)]\), preserving the whole second coefficient action.

Source: derived here.
-/
theorem productActionCokernel_second_class (z : M) (hz : ∀ m : M, z * m = m * z)
    (X : Action C P) (n : N) (q : X.V) :
    (productActionCokernelModuleChart z hz X).hom
      (((cokernel (firstLoopActionDefect z hz X)).ρ (1, n)).asHom
        ((cokernel.π (firstLoopActionDefect z hz X)).hom q)) =
          (firstLoopActionDefect z hz X).hom.hom.range.mkQ ((X.ρ (1, n)).asHom q) := by
  have h := congrArg (fun f : X.V ⟶ (cokernel (firstLoopActionDefect z hz X)).V => f q)
    ((cokernel.π (firstLoopActionDefect z hz X)).comm (1, n))
  rw [← h]
  exact productActionCokernelModuleChart_value z hz X ((X.ρ (1, n)).asHom q)

end MathlibExt.ProductActionScalar
