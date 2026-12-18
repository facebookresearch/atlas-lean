/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExtTest.LinearAlgebra.TensorProduct.NonflatSimultaneousRelationKernelTests
public import MathlibExt.LinearAlgebra.Quotient.PiSimultaneousKernelLayerCoherence
public import MathlibExt.LinearAlgebra.TensorProduct.PiTensorSimultaneousKernelLayerCoherence

/-!
# Original quotient-layer controls for a genuine nonflat-created common kernel

For the actual integral A=diag(8,4), upper/lower relation actions and M=ZMod2,
the original [g₁] is not in their common quotient kernel, while [1⊗g₁] is a
nonzero common tensor-kernel class. Quotienting by the actual common kernels
therefore retains a nonzero original quotient layer but kills the tensor class.
Actual bijective reindexing preserves these original zero/nonzero layer values.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open scoped TensorProduct

namespace MathlibExtTest.NonflatSimultaneousKernelLayers

open MathlibExt.FiniteRelationCoefficient MathlibExt.PiRelationCoefficient
open MathlibExt.PiRelationReindex
open IntegralTwoRelationEndPairs IntegralTwoRelationQuotientControls
open NonflatTwoRelationTensorControls NonflatSimultaneousRelationKernel
open FinitePiRelationNonflat FinitePiBijectiveReindexNonflat

/-- **The original generator retains a nonzero class modulo the actual common kernel.**
For C=V/range A and K=⋂ⱼker(relationQuotientEnd Fⱼ), [g₁] is not in K.
Its quotient class in C/K is therefore nonzero by the native quotient-zero
criterion. The original integral presentation and both action maps are retained.

Source: derived here.
-/
theorem original_commonKernel_layer_gen1_nonzero :
    (Submodule.Quotient.mk (Submodule.Quotient.mk gen1 : C) :
      C ⧸ (⨅ j, (relationQuotientEnd (F j)).ker)) ≠ 0 := by
  intro hz
  exact original_gen1_not_simultaneous_kernel (Submodule.Quotient.eq_zero_iff_mem.mp hz)

/-- **The nonzero original tensor class is killed by quotienting its actual common kernel.**
For Q=(M⊗V)/coefficientRange and K_M=⋂ⱼker(tensorRelationEnd M Fⱼ),
t=[1⊗g₁] is nonzero in Q and lies in K_M. Thus its actual quotient class
in Q/K_M is zero. This does not tensor C/K or assert exactness of the nonflat M.

Source: derived here.
-/
theorem tensor_commonKernel_layer_gen1_zero :
    (Submodule.Quotient.mk
      (Submodule.Quotient.mk ((1 : M) ⊗ₜ[ℤ] gen1) : Q) :
      Q ⧸ (⨅ j, (tensorRelationEnd M (F j)).ker)) = 0 :=
  Submodule.Quotient.eq_zero_iff_mem.mpr tensor_gen1_simultaneous_kernel_nonzero.2

/-- **The original quotient layer and tensor common-kernel layer have distinct actual values.**
For the same original A,F,M, the original class of [g₁] in C/K is nonzero,
and the class of the nonzero tensor generator in Q/K_M is zero. Both layers
are the actual kernels of their original action maps, not an expected tensor model.

Source: derived here.
-/
theorem original_and_nonflat_commonKernel_layer_control :
    (Submodule.Quotient.mk (Submodule.Quotient.mk gen1 : C) :
      C ⧸ (⨅ j, (relationQuotientEnd (F j)).ker)) ≠ 0 ∧
      (Submodule.Quotient.mk
        (Submodule.Quotient.mk ((1 : M) ⊗ₜ[ℤ] gen1) : Q) :
        Q ⧸ (⨅ j, (tensorRelationEnd M (F j)).ker)) = 0 :=
  ⟨original_commonKernel_layer_gen1_nonzero, tensor_commonKernel_layer_gen1_zero⟩

/-- **The actual original third-factor tensor class vanishes only in the common-kernel layer.**
For w₂≠0 in the original Fin3 tensor quotient Q₃, its common-kernel
membership gives a zero class in Q₃/K_M, with both original F operators in each
factor. Its ambient nonzero value and layer-zero value are retained separately.

Source: derived here.
-/
theorem third_factor_commonKernel_layer_zero :
    w₂ ≠ 0 ∧ (Submodule.Quotient.mk w₂ :
      Q₃ ⧸ (⨅ j, (tensorRelationEnd M
        (piRelationPair (fun _ : Fin 3 => A) (fun _ => F j))).ker)) = 0 :=
  ⟨w₂_nonzero, Submodule.Quotient.eq_zero_iff_mem.mpr third_tensor_class_simultaneous_kernel⟩

/-- **Actual finite reindexing retains the zero layer of the nonzero third-factor class.**
For e=swap(0,2), the actual simultaneous tensor-kernel quotient isomorphism
maps the class of w₂ to the class of v₀. Both are zero in their layers because
the original nonzero classes lie in the actual common kernels. No quotient/tensor
interchange or flatness conclusion is inferred.

Source: derived here.
-/
theorem actual_swap_commonKernel_layer_zero :
    piReindexTensorSimultaneousKernelQuotientIso (M := M) e
        (fun _ : Fin 3 => A) (fun j _ => F j) (Submodule.Quotient.mk w₂) =
      (0 : Q₃ ⧸ (⨅ j, (tensorRelationEnd M
        (piRelationPair (fun _ : Fin 3 => A) (fun _ => F j))).ker)) := by
  rw [third_factor_commonKernel_layer_zero.2, map_zero]

/-- **The actual inverse finite reindexing recovers the original simultaneous tensor class.**
For q=w₂ in the actual original simultaneous tensor kernel, the earned kernel
isomorphism sends q to its actual permuted class and the native inverse recovers
q. This is a subtype roundtrip on the original nonzero coefficient-range quotient.

Source: derived here.
-/
theorem actual_simultaneous_kernel_inverse_roundtrip :
    (piReindexTensorSimultaneousKernelIso (M := M) e
      (fun _ : Fin 3 => A) (fun j _ => F j)).symm
      (piReindexTensorSimultaneousKernelIso (M := M) e
        (fun _ : Fin 3 => A) (fun j _ => F j)
        ⟨w₂, third_tensor_class_simultaneous_kernel⟩) =
      ⟨w₂, third_tensor_class_simultaneous_kernel⟩ :=
  (piReindexTensorSimultaneousKernelIso (M := M) e
    (fun _ : Fin 3 => A) (fun j _ => F j)).symm_apply_apply _

end MathlibExtTest.NonflatSimultaneousKernelLayers
