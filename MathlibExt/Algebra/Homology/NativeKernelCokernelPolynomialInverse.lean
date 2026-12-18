/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.NativeKernelCokernelBridge

/-!
# A verified original polynomial relation earns an explicit native bridge inverse

The original relation d²+d=0 yields a native kernel lift of identity+d
and a native cokernel descent. Their actual inclusion/projection equations
give inverse bridge maps without assuming the desired isomorphism.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC

namespace MathlibExt.KernelCokernelBridge

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
variable {X : C} (d : X ⟶ X) [HasKernel d] [HasCokernel d]

/-- **The verified original polynomial relation gives an actual kernel-valued projection.**
Fix a preadditive category \(C\), an original endomorphism
\(d:X\to X\), its native kernel and cokernel, and the verified
relation \(h_d:d^2+d=0\). Write \(\beta_d=\iota_d\pi_d\).

For \(d:X\to X\) with \(d^2+d=0\), the original \(p=\mathrm{id}_X+d\) satisfies
\(pd=0\). Hence native kernel.lift gives \(\ell:X\to\ker d\), retaining \(p\).

Source: derived here.
-/
def polynomialKernelLift (hd : d ≫ d + d = 0) : X ⟶ kernel d :=
  kernel.lift d (𝟙 X + d) (by
    calc
      (𝟙 X + d) ≫ d = d + d ≫ d := by rw [Preadditive.add_comp, Category.id_comp]
      _ = d ≫ d + d := add_comm _ _
      _ = 0 := hd)

/-- **The polynomial kernel lift retains the actual identity-plus-defect map.**
Fix a preadditive category \(C\), an original endomorphism
\(d:X\to X\), its native kernel and cokernel, and the verified
relation \(h_d:d^2+d=0\). Write \(\beta_d=\iota_d\pi_d\).

For \(d,hd\) above, the exact native equation is
\(\ell\iota_d=\mathrm{id}_X+d\), on the original object \(X\).

Source: derived here.
-/
theorem polynomialKernelLift_ι (hd : d ≫ d + d = 0) :
    polynomialKernelLift d hd ≫ kernel.ι d = 𝟙 X + d :=
  kernel.lift_ι _ _ _

/-- **The original defect kills the actual polynomial kernel lift.**
Fix a preadditive category \(C\), an original endomorphism
\(d:X\to X\), its native kernel and cokernel, and the verified
relation \(h_d:d^2+d=0\). Write \(\beta_d=\iota_d\pi_d\).

The same verified relation gives \(d\ell=0\). Native monicity of \(\iota_d\)
proves the equation on the actual kernel-valued map, not only its carrier image.

Source: derived here.
-/
theorem defect_comp_polynomialKernelLift (hd : d ≫ d + d = 0) :
    d ≫ polynomialKernelLift d hd = 0 := by
  apply (cancel_mono (kernel.ι d)).mp
  rw [Category.assoc, polynomialKernelLift_ι, Preadditive.comp_add, Category.comp_id,
    zero_comp, add_comm]
  exact hd

/-- **The verified polynomial lift descends through the original native cokernel.**
Fix a preadditive category \(C\), an original endomorphism
\(d:X\to X\), its native kernel and cokernel, and the verified
relation \(h_d:d^2+d=0\). Write \(\beta_d=\iota_d\pi_d\).

For \(d^2+d=0\), native cokernel.desc gives
\(\gamma:\operatorname{coker}d\to\ker d\), with \(\pi_d\gamma=\ell\).
Every map is constructed from the original operator and relation.

Source: derived here.
-/
def polynomialBridgeInverse (hd : d ≫ d + d = 0) : cokernel d ⟶ kernel d :=
  cokernel.desc d (polynomialKernelLift d hd) (defect_comp_polynomialKernelLift d hd)

/-- **The constructed inverse retains its original descent equation.**
Fix a preadditive category \(C\), an original endomorphism
\(d:X\to X\), its native kernel and cokernel, and the verified
relation \(h_d:d^2+d=0\). Write \(\beta_d=\iota_d\pi_d\).

For \(d,hd\), the actual native maps satisfy \(\pi_d\gamma=\ell\), with
\(\ell\iota_d=\mathrm{id}+d\) as above.

Source: derived here.
-/
theorem polynomialBridgeInverse_π (hd : d ≫ d + d = 0) :
    cokernel.π d ≫ polynomialBridgeInverse d hd = polynomialKernelLift d hd :=
  cokernel.π_desc _ _ _

/-- **The verified original relation gives the native kernel-to-cokernel isomorphism.**
Fix a preadditive category \(C\), an original endomorphism
\(d:X\to X\), its native kernel and cokernel, and the verified
relation \(h_d:d^2+d=0\). Write \(\beta_d=\iota_d\pi_d\).

For an actual \(d:X\to X\) with \(d^2+d=0\), the native bridge
\(\beta_d=\iota_d\pi_d\) and the constructed \(\gamma\) are inverse.
No result-isomorphism, flatness, global invariants or kernel-preservation premise is assumed.

Source: derived here.
-/
def polynomialBridgeIso (hd : d ≫ d + d = 0) : kernel d ≅ cokernel d where
  hom := nativeBridge d
  inv := polynomialBridgeInverse d hd
  hom_inv_id := by
    apply (cancel_mono (kernel.ι d)).mp
    simp [nativeBridge, polynomialBridgeInverse, polynomialKernelLift, Category.assoc,
      Preadditive.comp_add, Preadditive.add_comp]
  inv_hom_id := by
    apply (cancel_epi (cokernel.π d)).mp
    simp [nativeBridge, polynomialBridgeInverse, polynomialKernelLift, Category.assoc,
      Preadditive.comp_add, Preadditive.add_comp]

/-- **The earned bridge isomorphism keeps the original native bridge morphism.**
Fix a preadditive category \(C\), an original endomorphism
\(d:X\to X\), its native kernel and cokernel, and the verified
relation \(h_d:d^2+d=0\). Write \(\beta_d=\iota_d\pi_d\).

For \(d,hd\), the forward map is exactly \(\iota_d\pi_d\); the original
kernel inclusion and quotient projection are retained.

Source: derived here.
-/
theorem polynomialBridgeIso_hom (hd : d ≫ d + d = 0) :
    (polynomialBridgeIso d hd).hom = nativeBridge d := rfl

end MathlibExt.KernelCokernelBridge
