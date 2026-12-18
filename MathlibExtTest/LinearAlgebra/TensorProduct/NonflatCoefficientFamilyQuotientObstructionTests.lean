/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Quotient.OperatorFamilyQuotientInjectivityObstruction
public import MathlibExt.LinearAlgebra.TensorProduct.TensorCoefficientFamilyKernelNaturality
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.Data.ZMod.Basic
public meta import Lean.Elab.Tactic.Omega

/-!
# An actual nonflat coefficient-map obstruction on simultaneous-kernel quotient layers

Use the injective integral coefficient map ×2:ℤ→ℤ and the genuine tensor
coefficient V=ZMod2. Tensoring this map sends the nonzero pure tensor 1⊗1 to
2⊗1=1⊗(2•1)=0. The simultaneous families here consist of the actual identity
endomorphism, whose common kernel is zero, so the same original pure tensor
has a nonzero quotient-layer class killed by the actual coefficient map.

This is a concrete failure of quotient injectivity after a nonflat tensor
coefficient, not an assumed exactness or kernel-comparison premise.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open scoped TensorProduct

namespace MathlibExtTest.NonflatCoefficientFamilyLayer

open MathlibExt.RelationKernelLattice

/-- **The original integral coefficient map is multiplication by two.**
For the actual ℤ-module ℤ, u(x)=2x is the native scalar multiple of its
identity linear map. Its domain and codomain are the original integral module,
with no change of coefficient carrier or replacement map.

Source: derived here.
-/
def twoMap : ℤ →ₗ[ℤ] ℤ := (2 : ℤ) • LinearMap.id

/-- **The original integral coefficient map is injective.**
For x,y∈ℤ, twoMap(x)=twoMap(y) means 2x=2y; integral arithmetic cancels
this actual nonzero coefficient. This is genuine source injectivity before the
nonflat tensor step, not an expected quotient injectivity assumption.

Source: derived here.
-/
theorem twoMap_injective : Function.Injective twoMap := by
  intro x y h
  change (2 : ℤ) * x = 2 * y at h
  omega

/-- **The original tensor carrier uses the actual torsion coefficient ZMod2.**
Let T=ℤ⊗_ℤ ZMod2 with its native ℤ-module structure. The pure tensor
w=1⊗1 lies in this same original carrier, before taking any kernel quotient.

Source: derived here.
-/
abbrev T := ℤ ⊗[ℤ] ZMod 2

/-- **The actual original nonflat tensor witness is the pure tensor one by one.**
For T=ℤ⊗_ℤ ZMod2, set w=(1:ℤ)⊗(1:ZMod2). The native tensor left
unitor reads w as the nonzero original torsion coefficient 1.

Source: derived here.
-/
def w : T := (1 : ℤ) ⊗ₜ[ℤ] (1 : ZMod 2)

/-- **The actual original pure tensor witness is nonzero.**
For w above, applying the native TensorProduct.lid ℤ (ZMod2) gives 1.
Since 1≠0 in ZMod2, w≠0 in the same actual tensor carrier; no flatness,
expected kernel model or opaque computational class is assumed.

Source: derived here.
-/
theorem w_ne_zero : w ≠ 0 := by
  intro hz
  have h := congrArg (TensorProduct.lid ℤ (ZMod 2)) hz
  have h1 : (1 : ZMod 2) = 0 := by
    simpa only [w, TensorProduct.lid_tmul, one_smul, map_zero] using h
  exact (by decide : (1 : ZMod 2) ≠ 0) h1

/-- **Tensoring the actual injective integral coefficient map kills its nonzero pure tensor.**
The native coefficient map u⊗id acts on w as 2⊗1. Tensor balance writes
this as 1⊗(2•1), and the actual ZMod2 scalar value is zero. The original
integral map remains injective, but its native tensor coefficient map kills w.

Source: derived here.
-/
theorem tensor_twoMap_w_zero :
    TensorProduct.map twoMap (LinearMap.id : ZMod 2 →ₗ[ℤ] ZMod 2) w = 0 := by
  rw [w, TensorProduct.map_tmul]
  change (2 : ℤ) ⊗ₜ[ℤ] (1 : ZMod 2) = 0
  have he : (2 : ℤ) ⊗ₜ[ℤ] (1 : ZMod 2) =
      (1 : ℤ) ⊗ₜ[ℤ] ((2 : ℤ) • (1 : ZMod 2)) := by
    simpa only [smul_eq_mul, mul_one] using
      (TensorProduct.smul_tmul (2 : ℤ) (1 : ℤ) (1 : ZMod 2))
  rw [he]
  have h2 : (2 : ℤ) • (1 : ZMod 2) = 0 := by decide
  rw [h2, TensorProduct.tmul_zero]

/-- **The original common-kernel family consists of the actual tensor identity.**
For the singleton operator index Unit, a(*)=id_T. Its simultaneous kernel
is zero, so quotienting by it retains the same original pure tensor class.
This is an actual nonempty operator family, not an empty-family vacuity.

Source: derived here.
-/
def a : Unit → Module.End ℤ T := fun _ => 1

/-- **The actual tensor identity family has zero simultaneous kernel.**
For T and singleton a above, an element is in ⋂ker a iff id_T(x)=0.
Thus the common kernel is the actual bottom submodule; no kernel-decomposition
or expected zero-object conclusion is supplied as a premise.

Source: derived here.
-/
theorem a_kernel_bot : (⨅ j, (a j).ker) = ⊥ := by
  apply Submodule.ext
  intro x
  simp only [Submodule.mem_iInf, a, Module.End.one_eq_id,
    LinearMap.mem_ker, LinearMap.id_apply, Submodule.mem_bot]
  simp

/-- **The original pure tensor retains a nonzero class in the actual family-kernel quotient.**
For T,w,a, the quotient class [w] modulo ⋂ker a is nonzero because that
kernel is zero and w≠0. Both the tensor carrier and singleton original
identity action are retained; no quotient model is changed.

Source: derived here.
-/
theorem quotient_w_ne_zero : (Submodule.Quotient.mk w : T ⧸ (⨅ j, (a j).ker)) ≠ 0 := by
  intro hz
  have hw := Submodule.Quotient.eq_zero_iff_mem.mp hz
  rw [a_kernel_bot, Submodule.mem_bot] at hw
  exact w_ne_zero hw

/-- **The actual coefficient tensor map descends to the original singleton quotient layer.**
For u=twoMap⊗id:T→T, both source and target families are a(*)=id_T.
Their common kernel is zero, so the precise native quotient containment holds.
No injectivity or exactness of this tensor map is assumed.

Source: derived here.
-/
theorem tensor_twoMap_kernel_containment :
    (⨅ j, (a j).ker) ≤ (⨅ j, (a j).ker).comap
      (TensorProduct.map twoMap (LinearMap.id : ZMod 2 →ₗ[ℤ] ZMod 2)) := by
  rw [a_kernel_bot]
  exact bot_le

/-- **The actual nonzero quotient-layer witness is killed after the nonflat coefficient step.**
For T,w,a and the native tensor coefficient map twoMap⊗id, native mapQ sends
[w] to zero while [w] is nonzero. The exact containment above is the only
quotient input; the actual pure tensor calculation supplies the obstruction.

Source: derived here.
-/
theorem native_quotient_nonflat_obstruction :
    (Submodule.Quotient.mk w : T ⧸ (⨅ j, (a j).ker)) ≠ 0 ∧
      Submodule.mapQ (⨅ j, (a j).ker) (⨅ j, (a j).ker)
        (TensorProduct.map twoMap (LinearMap.id : ZMod 2 →ₗ[ℤ] ZMod 2))
        tensor_twoMap_kernel_containment (Submodule.Quotient.mk w) = 0 := by
  refine ⟨quotient_w_ne_zero, ?_⟩
  change Submodule.Quotient.mk
    (TensorProduct.map twoMap (LinearMap.id : ZMod 2 →ₗ[ℤ] ZMod 2) w) = 0
  rw [tensor_twoMap_w_zero, Submodule.Quotient.mk_zero]

end MathlibExtTest.NonflatCoefficientFamilyLayer
