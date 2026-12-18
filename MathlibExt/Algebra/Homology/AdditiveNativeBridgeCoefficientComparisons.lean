/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.NativeKernelCokernelPolynomialInverse

/-!
# Actual additive coefficient functors retain bridge comparison squares and polynomial laws

Native kernel and cokernel comparisons already exist for additive
coefficient functors. They carry the original bridge equation without
requiring exactness. A verified original polynomial relation also maps
to the target, where it earns the target's own native bridge inverse.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC uD vD

namespace MathlibExt.KernelCokernelBridge

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
variable {D : Type uD} [Category.{vD} D] [Preadditive D]

/-- **Every additive coefficient functor retains the original native bridge comparison.**
Fix preadditive categories \(C,D\), an actual additive functor
\(F:C\to D\), and an original endomorphism \(d:X\to X\).
The displayed native kernels and cokernels are those of \(d\) or \(F(d)\).

For \(F:C\to D\), an actual endomorphism \(d:X\to X\), and the original
and mapped native kernels and cokernels, one has
\(\kappa_d\beta_{F(d)}\chi_d=F(\beta_d)\), where
\(\chi_d:\mathrm{coker}\,F(d)\to F(\mathrm{coker}\,d)\) has its actual native direction.
The native comparisons are used without an exactness or comparison-isomorphism premise.

Source: derived here.
-/
theorem additiveBridgeComparison_square (F : C ⥤ D) [F.Additive]
    {X : C} (d : X ⟶ X) [HasKernel d] [HasCokernel d]
    [HasKernel (F.map d)] [HasCokernel (F.map d)] :
    kernelComparison d F ≫ nativeBridge (F.map d) ≫ cokernelComparison d F =
      F.map (nativeBridge d) := by
  have hs := congrArg (fun q => q ≫ cokernel.π (F.map d) ≫ cokernelComparison d F)
    (kernelComparison_comp_ι d F)
  simpa only [nativeBridge, Category.assoc, π_comp_cokernelComparison, Functor.map_comp]
    using hs

/-- **A verified original polynomial relation is preserved by actual coefficient additivity.**
Fix preadditive categories \(C,D\), an actual additive functor
\(F:C\to D\), and an original endomorphism \(d:X\to X\).
The displayed native kernels and cokernels are those of \(d\) or \(F(d)\).

For additive \(F\) and an original \(d\) with \(d^2+d=0\), the actual
target operator satisfies \(F(d)^2+F(d)=0\), by native map-comp, map-add and map-zero laws.
No exactness or new assignment-additivity assumption is introduced.

Source: derived here.
-/
theorem additive_mapped_polynomial (F : C ⥤ D) [F.Additive]
    {X : C} (d : X ⟶ X) (hd : d ≫ d + d = 0) :
    F.map d ≫ F.map d + F.map d = 0 := by
  rw [← Functor.map_comp, ← F.map_add, hd, F.map_zero]

/-- **The actual mapped operator earns its own native polynomial bridge inverse.**
Fix preadditive categories \(C,D\), an actual additive functor
\(F:C\to D\), and an original endomorphism \(d:X\to X\).
The displayed native kernels and cokernels are those of \(d\) or \(F(d)\).

For the same \(F,d,hd\), the original target kernel and cokernel admit
\(\ker F(d)\simeq\mathrm{coker}\,F(d)\), with forward map \(\iota_{F(d)}\pi_{F(d)}\).
This does not assert preservation of arbitrary kernels or tensor exactness.

Source: derived here.
-/
def additiveMappedPolynomialBridgeIso (F : C ⥤ D) [F.Additive]
    {X : C} (d : X ⟶ X) [HasKernel (F.map d)] [HasCokernel (F.map d)]
    (hd : d ≫ d + d = 0) : kernel (F.map d) ≅ cokernel (F.map d) :=
  polynomialBridgeIso (F.map d) (additive_mapped_polynomial F d hd)

/-- **Mapped polynomial lifts retain the original coefficient comparison.**
Fix preadditive categories \(C,D\), an actual additive functor
\(F:C\to D\), and an original endomorphism \(d:X\to X\).
The displayed native kernels and cokernels are those of \(d\) or \(F(d)\).

For the same actual data and an original kernel, the native equation is
\(F(\ell_d)\kappa_d=\ell_{F(d)}\), because both kernel-valued maps
have original target inclusion value \(\mathrm{id}_{F(X)}+F(d)\).

Source: derived here.
-/
theorem additive_polynomialKernelLift_comparison (F : C ⥤ D) [F.Additive]
    {X : C} (d : X ⟶ X) [HasKernel d] [HasCokernel d]
    [HasKernel (F.map d)] [HasCokernel (F.map d)] (hd : d ≫ d + d = 0) :
    F.map (polynomialKernelLift d hd) ≫ kernelComparison d F =
      polynomialKernelLift (F.map d) (additive_mapped_polynomial F d hd) := by
  apply (cancel_mono (kernel.ι (F.map d))).mp
  rw [Category.assoc, kernelComparison_comp_ι, ← Functor.map_comp,
    polynomialKernelLift_ι, polynomialKernelLift_ι, F.map_add, F.map_id]

end MathlibExt.KernelCokernelBridge
