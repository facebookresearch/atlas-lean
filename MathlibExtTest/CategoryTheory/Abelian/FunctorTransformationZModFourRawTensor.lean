/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.CategoryTheory.Abelian.FunctorTransformationZModFourData
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# An actual raw tensor defect over the original ZMod-four client

For `R = ZMod 4`, multiplication by `4` on `ℤ` is injective. Its actual
tensor map on `R ⊗[ℤ] ℤ` is zero, while the original tensor `1 ⊗ 1` is
nonzero by the native right unitor. The defect is separate from the native
Ext laws for exact identity and scalar-restriction functors. No Ext map
for this nonexact tensor operation is used.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits TensorProduct

namespace CategoryTheory.Abelian.Ext.FunctorTransformationZModFourTests

/-- **The actual integer map is multiplication by `4` on the original module `ℤ`.**
\(m_4:\mathbb Z\to\mathbb Z, \quad m_4(n)= 4n\).

Source: the native scalar multiple of the identity linear map.
-/
def integerFour : ℤ →ₗ[ℤ] ℤ := (4 : ℤ) • LinearMap.id

/-- **The original multiplication-by-four map on `ℤ` is injective.**
The integer scalar `4` is nonzero, so ordinary multiplication cancellation applies.

\(m_4\text{ is injective}\).

Source: the original integral domain.
-/
theorem integerFour_injective : Function.Injective integerFour := by
  intro m n h
  change (4 : ℤ) • m = (4 : ℤ) • n at h
  have hmul : (4 : ℤ) * m = 4 * n := by simpa only [zsmul_eq_mul] using h
  exact mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by decide) hmul

/-- **The actual raw tensor map is `id_R ⊗ integerFour` on `R ⊗[ℤ] ℤ`.**
Here `R = ZMod 4` has its original integer module structure.

\(T_4= \mathrm{id}_R\otimes m_4\).

Source: the native tensor-product map of the two displayed linear maps.
-/
def rawTensorFour : R ⊗[ℤ] ℤ →ₗ[ℤ] R ⊗[ℤ] ℤ :=
  TensorProduct.map (LinearMap.id : R →ₗ[ℤ] R) integerFour

/-- **The integer scalar `4` annihilates every original element of `R = ZMod 4`.**
\(4x= 0\quad(x\in\mathbb Z/4\mathbb Z)\).

Source: the original finite-ring characteristic.
-/
theorem four_zsmul (x : R) : (4 : ℤ) • x = 0 := by
  rw [zsmul_eq_mul, show (4 : R) = 0 by decide, zero_mul]

/-- **The actual raw tensor map vanishes on every original pure tensor.**
For `x : R = ZMod 4` and `n : ℤ`, balancing transfers `4` to `x`.

\(T_4(x\otimes n)= x\otimes4n= 4x\otimes n= 0\).

Source: the native tensor relation and original scalar identity.
-/
theorem rawTensorFour_tmul (x : R) (n : ℤ) : rawTensorFour (x ⊗ₜ[ℤ] n) = 0 := by
  change (TensorProduct.map (LinearMap.id : R →ₗ[ℤ] R) integerFour) (x ⊗ₜ[ℤ] n) = 0
  rw [TensorProduct.map_tmul]
  change x ⊗ₜ[ℤ] ((4 : ℤ) • n) = 0
  rw [← TensorProduct.smul_tmul, four_zsmul, TensorProduct.zero_tmul]

/-- **The original raw tensor map `id_R ⊗ integerFour` is the zero linear map.**
For `R = ZMod 4`, native tensor induction extends the actual pure-tensor values.

\(T_4= 0\).

Source: the native tensor generation and original values.
-/
theorem rawTensorFour_eq_zero : rawTensorFour = 0 := by
  apply LinearMap.ext
  intro z
  change rawTensorFour z = 0
  refine TensorProduct.induction_on z ?_ ?_ ?_
  · exact rawTensorFour.map_zero
  · intro x n
    exact rawTensorFour_tmul x n
  · intro x y hx hy
    rw [rawTensorFour.map_add, hx, hy, zero_add]

/-- **The original tensor `1 ⊗ 1` is nonzero in `(ZMod 4) ⊗[ℤ] ℤ`.**
The actual native right unitor sends it to `1 : R`, which is nonzero.

\(1\otimes1\ne0\quad\text{in }R\otimes_{\mathbb Z}\mathbb Z\).

Source: the native tensor unitor.
-/
theorem original_tensor_one_ne_zero : ((1 : R) ⊗ₜ[ℤ] (1 : ℤ)) ≠ 0 := by
  intro h
  have hv := congrArg (TensorProduct.rid ℤ R) h
  have hz : (1 : R) = 0 := by simpa only [TensorProduct.rid_tmul, one_smul, map_zero] using hv
  exact one_ne_zero hz

/-- **The actual raw tensor map kills the nonzero original tensor `1 ⊗ 1`.**
Here `R = ZMod 4`, while the original integer map `integerFour` is injective.

\(T_4(1\otimes1)= 0\).

Source: the original tensor value and the proved zero map.
-/
theorem original_tensor_one_killed : rawTensorFour ((1 : R) ⊗ₜ[ℤ] (1 : ℤ)) = 0 := by
  rw [rawTensorFour_eq_zero]
  rfl

/-- **The actual raw tensor map is not injective despite the original integer map being injective.**
For `R = ZMod 4`, the original `1 ⊗ 1` and `0` have the same tensor image.

\(T_4\text{ is not injective}\).

Source: the actual nonzero tensor and its original zero image.
-/
theorem rawTensorFour_not_injective : ¬ Function.Injective rawTensorFour := by
  intro h
  apply original_tensor_one_ne_zero
  exact h (original_tensor_one_killed.trans rawTensorFour.map_zero.symm)

end CategoryTheory.Abelian.Ext.FunctorTransformationZModFourTests
