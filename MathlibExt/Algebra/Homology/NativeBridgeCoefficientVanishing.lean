/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.NativeKernelCokernelBridge

/-!
# Original defect coefficients vanish on native kernel and quotient objects

The original operator coefficient induces zero on its actual kernel
and quotient. More generally, actual factorized coefficients give
zero by the native inclusion and projection equations.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC

namespace MathlibExt.KernelCokernelBridge

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]

/-- **An actual coefficient killed by the original kernel inclusion induces zero.**
Fix a category \(C\) with zero morphisms and the native kernel or
cokernel displayed in the statement. All operator and coefficient
maps retain their original source and target objects.

For \(d:X\to X\), \(e:Y\to Y\), and \(df=fe\), if the original equation
\(\iota_df=0\) holds, then the native induced coefficient \(K(f):\ker d\to\ker e\) is zero.
The hypothesis concerns the original ambient coefficient, not the desired induced map.

Source: derived here.
-/
theorem nativeKernelCoefficient_eq_zero {X Y : C} (d : X ⟶ X) (e : Y ⟶ Y)
    [HasKernel d] [HasKernel e] (f : X ⟶ Y) (h : d ≫ f = f ≫ e)
    (hf : kernel.ι d ≫ f = 0) : kernel.map d e f f h = 0 := by
  apply (cancel_mono (kernel.ι e)).mp
  simp [kernel.map, hf]

/-- **An actual coefficient killed by the original quotient projection induces zero.**
Fix a category \(C\) with zero morphisms and the native kernel or
cokernel displayed in the statement. All operator and coefficient
maps retain their original source and target objects.

For \(d:X\to X\), \(e:Y\to Y\), and \(f:X\to Y\) with \(df=fe\),
the ambient equation \(f\pi_e=0\)
implies the native quotient coefficient \(Q(f):\mathrm{coker}\,d\to\mathrm{coker}\,e\) is zero.
No vanishing condition on an unknown derived or quotient map is assumed.

Source: derived here.
-/
theorem nativeCokernelCoefficient_eq_zero {X Y : C} (d : X ⟶ X) (e : Y ⟶ Y)
    [HasCokernel d] [HasCokernel e] (f : X ⟶ Y) (h : d ≫ f = f ≫ e)
    (hf : f ≫ cokernel.π e = 0) : cokernel.map d e f f h = 0 := by
  apply (cancel_epi (cokernel.π d)).mp
  simp [cokernel.map, hf]

/-- **The original defect itself gives the zero native kernel coefficient.**
Fix a category \(C\) with zero morphisms and the native kernel or
cokernel displayed in the statement. All operator and coefficient
maps retain their original source and target objects.

For any actual endomorphism \(d:X\to X\), native inclusion gives
\(K(d)=0\) on \(\ker d\), by \(\iota_dd=0\). This retains the original operator.

Source: derived here.
-/
theorem nativeKernel_defectCoefficient_zero {X : C} (d : X ⟶ X) [HasKernel d] :
    kernel.map d d d d (by rfl) = 0 :=
  nativeKernelCoefficient_eq_zero d d d (by rfl) (kernel.condition d)

/-- **The original defect itself gives the zero native quotient coefficient.**
Fix a category \(C\) with zero morphisms and the native kernel or
cokernel displayed in the statement. All operator and coefficient
maps retain their original source and target objects.

For any actual \(d\), the original projection equation \(d\pi_d=0\)
gives \(Q(d)=0\) on \(\mathrm{coker}\,d\), independently of \(\beta_d\)'s invertibility.

Source: derived here.
-/
theorem nativeCokernel_defectCoefficient_zero {X : C} (d : X ⟶ X) [HasCokernel d] :
    cokernel.map d d d d (by rfl) = 0 :=
  nativeCokernelCoefficient_eq_zero d d d (by rfl) (cokernel.condition d)

end MathlibExt.KernelCokernelBridge
