/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.Algebra.Homology.NoncommMatrixKernelCokernelBridge
public import MathlibExtTest.Algebra.Homology.RegularMatrixTwoActionScalarRestriction
public import MathlibExt.Algebra.Homology.ProductActionScalarBridgeComparisons

/-!
# Actual scalar restriction retains the zero bridge and original nonzero matrix objects

The existing exact native restriction from the matrix ring to integers
carries the original bridge square. It retains the original nonzero
kernel and quotient controls and the nonmonic ambient coefficient.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExtTest.NoncommMatrixScalarBridge

open CategoryTheory CategoryTheory.Limits
open MathlibExt.KernelCokernelBridge MathlibExt.ProductActionScalar
open MathlibExtTest.RegularMatrixTwoAction MathlibExtTest.NoncommMatrixBridge

local notation "g" => (Multiplicative.ofAdd 1 : Multiplicative ℕ)
local notation "d" => firstLoopActionDefect (R := S) g (fun m => mul_comm _ _) X

/-- **The exact native scalar comparison carries the original matrix bridge to zero.**
Let \(\phi:\mathbb Z\to S=M_2(\mathbb Z/4)\) be the actual scalar map and
\(H=H_\phi\) its published action restriction. The original comparison square
gives \(\beta_{H(d)}=0\), retaining both action loops and the actual native objects.

Source: derived here.
-/
theorem restricted_native_bridge_zero : nativeBridge (H.map d) = 0 := by
  apply (cancel_epi (scalarActionKernelIso φ g (fun m => mul_comm _ _) X).hom).mp
  rw [scalarActionBridge_square, matrix_native_bridge_zero, Functor.map_zero,
    zero_comp, comp_zero]

/-- **The original restricted kernel element is still killed by the actual bridge.**
The published restricted element \(k_e\ne0\) has original inclusion value
\(e\), and the native restricted bridge satisfies \(\beta_{H(d)}(k_e)=0\).
This is an actual scalar-restriction value, not a new kernel-element construction.

Source: derived here.
-/
theorem restricted_nonzero_kernel_bridge_value :
    restrictedKernelE ≠ 0 ∧ (nativeBridge (H.map d)).hom restrictedKernelE = 0 := by
  refine ⟨restrictedKernelE_nonzero, ?_⟩
  rw [restricted_native_bridge_zero]
  rfl

/-- **The actual scalar-restricted bridge remains nonmonic.**
On the original restricted native objects, \(k_e\ne0\) and
\(\beta_{H(d)}(k_e)=\beta_{H(d)}(0)=0\). Hence the bridge is not monic over integers.

Source: derived here.
-/
theorem restricted_bridge_not_mono : ¬ Mono (nativeBridge (H.map d)) := by
  intro h
  letI := h
  have hm : Mono (nativeBridge (H.map d)).hom := inferInstance
  have hi := (ModuleCat.mono_iff_injective (nativeBridge (H.map d)).hom).mp hm
  have hk : (nativeBridge (H.map d)).hom restrictedKernelE =
      (nativeBridge (H.map d)).hom 0 := by
    rw [restricted_native_bridge_zero]
    rfl
  exact restrictedKernelE_nonzero (hi hk)

/-- **The original nonzero quotient prevents epimorphic scalar-restricted bridge values.**
The published restricted quotient unit \(q_I\ne0\) retains its original
representative, whereas every actual \(\beta_{H(d)}\)-value is zero. Thus the bridge is not epic.

Source: derived here.
-/
theorem restricted_bridge_not_epi : ¬ Epi (nativeBridge (H.map d)) := by
  intro h
  letI := h
  have he : Epi (nativeBridge (H.map d)).hom := inferInstance
  have hs := (ModuleCat.epi_iff_surjective (nativeBridge (H.map d)).hom).mp he
  obtain ⟨x, hx⟩ := hs restrictedQuotientI
  rw [restricted_native_bridge_zero] at hx
  exact restrictedQuotientI_nonzero hx.symm

/-- **The original ambient coefficient remains nonzero and nonmonic after restriction.**
For the published coefficient \(p=2E_{12}\), exact scalar restriction keeps
\(H(p)\ne0\) and \(\neg\mathrm{Mono}(H(p))\), while the actual bridge is zero.
The old controls are reused once, with no fresh proof or source credit for them.

Source: derived here.
-/
theorem actual_restricted_ambient_control :
    H.map coefficient ≠ 0 ∧ ¬ Mono (H.map coefficient) ∧ nativeBridge (H.map d) = 0 :=
  ⟨restricted_coefficient_nonzero, restricted_coefficient_not_mono,
    restricted_native_bridge_zero⟩

end MathlibExtTest.NoncommMatrixScalarBridge
