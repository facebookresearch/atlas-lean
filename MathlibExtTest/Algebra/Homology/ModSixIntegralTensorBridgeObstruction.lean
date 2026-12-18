/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.Algebra.Homology.ModSixNativeBridgeOriginalClasses
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.LinearAlgebra.Span.Basic

/-!
# Actual nonflat integral tensoring destroys monicity beside an earned native bridge

Integer multiplication by six is injective. Tensoring with the original
ZMod6 module kills its nonzero unit tensor. This is a genuine monicity
obstruction, while the original two-action bridge remains invertible.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExtTest.ModSixTwoActionBridge

open CategoryTheory CategoryTheory.Limits
open MathlibExt.KernelCokernelBridge
open scoped TensorProduct

/-- **The original integral multiplication map uses the nonzero integer six.**
Let \(m_6:\mathbb Z\to\mathbb Z\) be the native integral linear map
\(x\mapsto6x\). Its definition retains the original source and target modules.

Source: derived here.
-/
def multiplicationSix : ℤ →ₗ[ℤ] ℤ := LinearMap.toSpanSingleton ℤ ℤ (6 : ℤ)

/-- **The original multiplication-by-six map is injective.**
For \(x,y\in\mathbb Z\), \(m_6(x)=m_6(y)\) implies \(x=y\),
because the original integer \(6\) is nonzero. This is the source map before tensoring.

Source: derived here.
-/
theorem multiplicationSix_injective : Function.Injective multiplicationSix := by
  intro x y h
  change x * (6 : ℤ) = y * 6 at h
  exact (mul_right_cancel₀ (by decide : (6 : ℤ) ≠ 0)) h

/-- **The original module supplies its nonzero unit tensor.**
Let \(u=1\otimes1\in(\mathbb Z/6)\otimes_{\mathbb Z}\mathbb Z\).
The native right-unit tensor isomorphism carries this original tensor to residue one.

Source: derived here.
-/
def unitTensor : TensorProduct ℤ (ZMod 6) ℤ := (1 : ZMod 6) ⊗ₜ[ℤ] (1 : ℤ)

/-- **The original unit tensor is nonzero.**
The actual native right-unit isomorphism sends \(u\) to \(1\ne0\) in
\(\mathbb Z/6\); thus \(u\ne0\) in the original tensor module.

Source: derived here.
-/
theorem unitTensor_nonzero : unitTensor ≠ 0 := by
  intro h
  have hx := congrArg (TensorProduct.rid ℤ (ZMod 6)) h
  have hunit : (1 : ZMod 6) = 0 := by simpa [unitTensor] using hx
  exact (by decide : (1 : ZMod 6) ≠ 0) hunit

/-- **The actual tensor coefficient uses the original multiplication map.**
Let \(T_6=1\otimes m_6\) on \((\mathbb Z/6)\otimes\mathbb Z\),
using native TensorProduct.map on the original pair of linear maps.

Source: derived here.
-/
def tensorMultiplicationSix : TensorProduct ℤ (ZMod 6) ℤ →ₗ[ℤ]
    TensorProduct ℤ (ZMod 6) ℤ :=
  TensorProduct.map (LinearMap.id : ZMod 6 →ₗ[ℤ] ZMod 6) multiplicationSix

/-- **The original injective coefficient kills the nonzero original tensor.**
The actual \(T_6\) satisfies \(T_6(u)=1\otimes6=0\), since
\(6\cdot1=0\) in the original module \(\mathbb Z/6\).

Source: derived here.
-/
theorem tensorMultiplicationSix_unit : tensorMultiplicationSix unitTensor = 0 := by
  change (1 : ZMod 6) ⊗ₜ[ℤ] (6 : ℤ) = 0
  have hs : (6 : ℤ) • (1 : ZMod 6) = 0 := by decide
  calc
    (1 : ZMod 6) ⊗ₜ[ℤ] (6 : ℤ) = ((6 : ℤ) • (1 : ZMod 6)) ⊗ₜ[ℤ] (1 : ℤ) := by
      simpa using (TensorProduct.smul_tmul (6 : ℤ) (1 : ZMod 6) (1 : ℤ)).symm
    _ = 0 := by rw [hs, TensorProduct.zero_tmul]

/-- **Actual nonflat tensoring fails to preserve the original injection.**
The original \(m_6\) is injective, but the actual \(1\otimes m_6\)
is not: it takes the nonzero original unit tensor and zero to the same value.
No tensor exactness or flatness hypothesis is supplied.

Source: derived here.
-/
theorem tensorMultiplicationSix_not_injective : ¬ Function.Injective tensorMultiplicationSix := by
  intro h
  exact unitTensor_nonzero (h (by rw [tensorMultiplicationSix_unit, map_zero]))

/-- **The genuine tensor obstruction coexists with the earned original bridge.**
On the same actual integral module, \(m_6\) is injective and
\(1\otimes m_6\) is not, while \(\beta_d:\ker d\to\mathrm{coker}\,d\)
is the native earned isomorphism with its nonzero original residue value.

Source: derived here.
-/
theorem actual_nonflat_bridge_control :
    Function.Injective multiplicationSix ∧
      ¬ Function.Injective tensorMultiplicationSix ∧ nativeBridge d ≠ 0 :=
  ⟨multiplicationSix_injective, tensorMultiplicationSix_not_injective, bridge_nonzero⟩

end MathlibExtTest.ModSixTwoActionBridge
