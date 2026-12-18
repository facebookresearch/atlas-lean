/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Preadditive.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels

/-!
# The original native kernel-to-cokernel bridge retains coefficient naturality

The native kernel inclusion followed by the native quotient projection
gives the actual bridge. Original intertwining coefficients preserve
this map, with no exactness or expected-isomorphism assertion.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC

namespace MathlibExt.KernelCokernelBridge

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]

/-- **The original native kernel projects to its original native cokernel.**
Fix a category \(C\) with zero morphisms, with the original native
kernels and cokernels of the displayed operators. All coefficient
maps are morphisms in \(C\).

For \(d:X\to X\) in a category with zero morphisms and its actual kernel and
cokernel, define \(\beta_d=\iota_d\pi_d:\ker d\to\operatorname{coker}d\).
This is a native morphism, not a new kernel or quotient factory.

Source: derived here.
-/
def nativeBridge {X : C} (d : X ⟶ X) [HasKernel d] [HasCokernel d] :
    kernel d ⟶ cokernel d := kernel.ι d ≫ cokernel.π d

/-- **Original coefficient intertwiners retain the native bridge square.**
Fix a category \(C\) with zero morphisms, with the original native
kernels and cokernels of the displayed operators. All coefficient
maps are morphisms in \(C\).

For \(d:X\to X\), \(e:Y\to Y\), and \(f:X\to Y\) with \(df=fe\), the actual
native maps satisfy \(K(f)\beta_e=\beta_dQ(f)\), with the original inclusion and projection.

Source: derived here.
-/
theorem nativeBridge_naturality {X Y : C} (d : X ⟶ X) (e : Y ⟶ Y)
    [HasKernel d] [HasCokernel d] [HasKernel e] [HasCokernel e]
    (f : X ⟶ Y) (h : d ≫ f = f ≫ e) :
    kernel.map d e f f h ≫ nativeBridge e = nativeBridge d ≫ cokernel.map d e f f h := by
  simp [nativeBridge, kernel.map, cokernel.map, Category.assoc]

/-- **A zero original bridge remains the zero coefficient under every intertwiner square.**
Fix a category \(C\) with zero morphisms, with the original native
kernels and cokernels of the displayed operators. All coefficient
maps are morphisms in \(C\).

For \(d:X\to X\), \(e:Y\to Y\), and \(f:X\to Y\) with \(df=fe\), if
\(\beta_d=0\), then the actual composite
\(K(f)\beta_e=0\). The conclusion concerns the original native coefficient maps.

Source: derived here.
-/
theorem nativeBridge_comp_eq_zero {X Y : C} (d : X ⟶ X) (e : Y ⟶ Y)
    [HasKernel d] [HasCokernel d] [HasKernel e] [HasCokernel e]
    (f : X ⟶ Y) (h : d ≫ f = f ≫ e) (hd : nativeBridge d = 0) :
    kernel.map d e f f h ≫ nativeBridge e = 0 := by
  rw [nativeBridge_naturality d e f h, hd, zero_comp]

end MathlibExt.KernelCokernelBridge
