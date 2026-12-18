/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.NativeKernelCokernelPolynomialInverse

/-!
# Earned polynomial bridge inverses retain original coefficient naturality

The already-constructed original bridge inverse carries each actual
intertwining coefficient. Native inverse cancellation proves the square
without a desired-isomorphism premise or a new comparison factory.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC

namespace MathlibExt.KernelCokernelBridge

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Preadditive C]

/-- **Verified polynomial bridge inverses preserve the original coefficient square.**
Fix a preadditive category \(C\), operators \(d:X\to X\),
\(e:Y\to Y\), their native kernels and cokernels, verified
relations \(h_d:d^2+d=0,h_e:e^2+e=0\), and \(f:X\to Y\) with \(df=fe\).

For \(d:X\to X\), \(e:Y\to Y\), verified \(d^2+d=e^2+e=0\), and \(df=fe\),
the constructed inverses satisfy \(\gamma_dK(f)=Q(f)\gamma_e\).
The proof cancels only the already-earned native bridge isomorphism.

Source: derived here.
-/
theorem polynomialBridgeInverse_naturality {X Y : C} (d : X ⟶ X) (e : Y ⟶ Y)
    [HasKernel d] [HasCokernel d] [HasKernel e] [HasCokernel e]
    (hd : d ≫ d + d = 0) (he : e ≫ e + e = 0)
    (f : X ⟶ Y) (h : d ≫ f = f ≫ e) :
    polynomialBridgeInverse d hd ≫ kernel.map d e f f h =
      cokernel.map d e f f h ≫ polynomialBridgeInverse e he := by
  change (polynomialBridgeIso d hd).inv ≫ kernel.map d e f f h =
    cokernel.map d e f f h ≫ (polynomialBridgeIso e he).inv
  apply (cancel_mono (polynomialBridgeIso e he).hom).mp
  change ((polynomialBridgeIso d hd).inv ≫ kernel.map d e f f h) ≫ nativeBridge e =
    (cokernel.map d e f f h ≫ (polynomialBridgeIso e he).inv) ≫
      (polynomialBridgeIso e he).hom
  rw [Category.assoc, nativeBridge_naturality, ← Category.assoc]
  change ((polynomialBridgeIso d hd).inv ≫ (polynomialBridgeIso d hd).hom) ≫
    cokernel.map d e f f h = _
  simp only [Iso.inv_hom_id, Category.id_comp, Category.assoc, Category.comp_id]

/-- **The inverse square retains the actual ambient coefficient values.**
Fix a preadditive category \(C\), operators \(d:X\to X\),
\(e:Y\to Y\), their native kernels and cokernels, verified
relations \(h_d:d^2+d=0,h_e:e^2+e=0\), and \(f:X\to Y\) with \(df=fe\).

With the same \(d,e,f,hd,he\), precomposing the constructed inverse square
with \(\pi_d\) gives \(\ell_dK(f)=f\ell_e\). Both sides retain the original ambient map \(f\).

Source: derived here.
-/
theorem polynomialKernelLift_naturality {X Y : C} (d : X ⟶ X) (e : Y ⟶ Y)
    [HasKernel d] [HasCokernel d] [HasKernel e] [HasCokernel e]
    (hd : d ≫ d + d = 0) (he : e ≫ e + e = 0)
    (f : X ⟶ Y) (h : d ≫ f = f ≫ e) :
    polynomialKernelLift d hd ≫ kernel.map d e f f h =
      f ≫ polynomialKernelLift e he := by
  apply (cancel_mono (kernel.ι e)).mp
  calc
    (polynomialKernelLift d hd ≫ kernel.map d e f f h) ≫ kernel.ι e =
        (𝟙 X + d) ≫ f := by
      simp [polynomialKernelLift, kernel.map, Category.assoc]
    _ = f ≫ (𝟙 Y + e) := by
      rw [Preadditive.add_comp, Preadditive.comp_add, Category.id_comp,
        Category.comp_id, h]
    _ = (f ≫ polynomialKernelLift e he) ≫ kernel.ι e := by
      rw [Category.assoc, polynomialKernelLift_ι]

end MathlibExt.KernelCokernelBridge
