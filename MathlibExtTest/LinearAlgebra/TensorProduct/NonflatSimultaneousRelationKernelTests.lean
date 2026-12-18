/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.TensorProduct.PiTensorSimultaneousKernelQuotientLayers
public import MathlibExtTest.LinearAlgebra.TensorProduct.FinitePiMixedCoefficientReindexControls

/-!
# A genuine nonflat simultaneous-kernel class of original integral relation actions

Keep R=ℤ, V=ℤ², A=diag(8,4), M=ZMod2 and the existing upper/lower
relation-paired actions. The original class [g₁] is not in the simultaneous
kernel, since the upper action sends it to [2g₀]≠0. Its nonzero tensor
class [1⊗g₁] lies in the simultaneous kernel: the upper tensor action is zero
and the lower action kills g₁. This is a genuine nonflat-created common kernel,
not tensor exactness or a replacement class. Original Fin3 reindexing preserves it.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open scoped TensorProduct

namespace MathlibExtTest.NonflatSimultaneousRelationKernel

open MathlibExt.FiniteRelationCoefficient MathlibExt.PiRelationCoefficient
open MathlibExt.PiRelationReindex
open IntegralTwoRelationEndPairs IntegralTwoRelationQuotientControls
open NonflatTwoRelationTensorControls FinitePiRelationNonflat
open FinitePiBijectiveReindexNonflat

/-- **The actual original operator pair consists of the upper and lower relation actions.**
For ℤ,V=Fin2→ℤ and A=diag(8,4), set F₀=upperPair,F₁=lowerPair.
Each is a genuine original relationEndPairs(A) element with its actual
presentation companion; no diagonalization or global centralizer is assumed.

Source: derived here.
-/
def F : Fin 2 → relationEndPairs A := ![upperPair, lowerPair]

/-- **The original upper coefficient is recovered from the same actual pair.**
For F above, F₀=upperPair. This records the original action responsible for
the nonzero quotient value [2g₀], preserving the same integral presentation.

Source: derived here.
-/
@[simp]
theorem F_zero : F (0 : Fin 2) = upperPair := rfl

/-- **The original lower coefficient is recovered from the same actual pair.**
For F above, F₁=lowerPair. This is the same relation companion and actual
coefficient map used to test common kernel membership on the original g₁ class.

Source: derived here.
-/
@[simp]
theorem F_one : F (1 : Fin 2) = lowerPair := rfl

/-- **The original integral generator is not in the simultaneous quotient-action kernel.**
For original q=[g₁]∈V/range(A), membership in ⋂ⱼker(relationQuotientEnd Fⱼ)
would put q in the upper kernel. Its actual upper value is [2g₀]≠0, so q
is excluded before changing coefficients, using the original quotient detector.

Source: derived here.
-/
theorem original_gen1_not_simultaneous_kernel :
    (Submodule.Quotient.mk gen1 : C) ∉
      ⨅ j, (relationQuotientEnd (F j)).ker := by
  intro h
  rw [Submodule.mem_iInf] at h
  have hz : relationQuotientEnd upperPair (Submodule.Quotient.mk gen1) = 0 := h 0
  rw [upper_quotient_gen1] at hz
  exact twice_gen0_class_nonzero hz

/-- **The lower original coefficient kills the same integral generator g₁.**
For the published lowerPair on V=ℤ², evaluate its actual coefficient map at
g₁=(0,1). The original matrix formula gives zero. This uses only its defining
finite coordinate data and preserves its relation companion and sign.

Source: derived here.
-/
theorem lower_gen1_zero : coefficientEnd lowerPair gen1 = 0 := by
  funext i
  fin_cases i <;> norm_num [lowerPair, coefficientEnd, gen1, lowerCoefficient, Matrix.toLin'_apply,
    Matrix.mulVec, Fin.sum_univ_two]

/-- **The actual lower tensor quotient action kills the nonzero original tensor class.**
For M=ZMod2 and t=[1M⊗g₁] in Q=(M⊗V)/coefficientRange M(range A),
the native tensorRelationEnd formula reduces its lower image to [1⊗0]=0.
The coefficient module remains the original nonflat M, with no exactness premise.

Source: derived here.
-/
theorem lower_tensor_gen1_zero :
    tensorRelationEnd M lowerPair
      (Submodule.Quotient.mk ((1 : M) ⊗ₜ[ℤ] gen1) : Q) = 0 := by
  rw [tensorRelationEnd_mk, LinearMap.lTensor_tmul, lower_gen1_zero,
    TensorProduct.tmul_zero, Submodule.Quotient.mk_zero]

/-- **The actual nonzero tensor generator is in the simultaneous original action kernel.**
For t=[1M⊗g₁]∈Q, the upper tensor action is zero and the actual lower
value is zero as proved above. Hence t lies in ⋂ⱼker(tensorRelationEnd M Fⱼ),
while t≠0 by the original nonflat quotient detector.

Source: derived here.
-/
theorem tensor_gen1_simultaneous_kernel_nonzero :
    (Submodule.Quotient.mk ((1 : M) ⊗ₜ[ℤ] gen1) : Q) ≠ 0 ∧
      (Submodule.Quotient.mk ((1 : M) ⊗ₜ[ℤ] gen1) : Q) ∈
        ⨅ j, (tensorRelationEnd M (F j)).ker := by
  refine ⟨tensor_gen1_class_nonzero, ?_⟩
  rw [Submodule.mem_iInf]
  intro j
  fin_cases j
  · change tensorRelationEnd M upperPair _ = 0
    rw [upper_tensor_relationEnd_zero, LinearMap.zero_apply]
  · exact lower_tensor_gen1_zero

/-- **The nonzero third-factor tensor class lies in the actual simultaneous Pi kernel.**
For Fin3 factors of the same A, use both original operators Fⱼ in every
factor. The existing w₂=[1M⊗Pi.single2 g₁] is nonzero and each tensor
Pi action kills it; the original finite chart detects only the same third factor.

Source: derived here.
-/
theorem third_tensor_class_simultaneous_kernel :
    w₂ ∈ ⨅ j, (tensorRelationEnd M
      (piRelationPair (fun _ : Fin 3 => A) (fun _ => F j))).ker := by
  rw [Submodule.mem_iInf]
  intro j
  apply (finitePiTensorQuotientChart M (fun _ : Fin 3 => A)).injective
  funext i
  have h := LinearMap.congr_fun
    (finitePiTensorQuotientChart_action (M := M) (fun _ : Fin 3 => A)
      (fun _ => F j)) w₂
  have hi := congrFun h i
  fin_cases j
  · simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      upper_tensor_relationEnd_zero, LinearMap.zero_apply, map_zero, Pi.zero_apply] using hi
  · fin_cases i <;> simpa [w₂, n₂, finitePiTensorQuotientChart_mk_tmul,
      lower_tensor_gen1_zero, tensorRelationEnd_mk, LinearMap.lTensor_tmul] using hi

/-- **Actual bijective factor transport preserves this original nonzero simultaneous tensor class.**
For e=swap(0,2), the earned tensor reindexing maps w₂ to v₀. Exact simultaneous
kernel transport puts v₀ in the reindexed family kernel, and the original
nonzero reindex theorem proves v₀≠0. No flatness or expected target model is used.

Source: derived here.
-/
theorem permuted_class_simultaneous_kernel_nonzero :
    v₀ ≠ 0 ∧ v₀ ∈ ⨅ j, (tensorRelationEnd M
      (piRelationPair (fun _ : Fin 3 => A) (fun _ => F j))).ker := by
  refine ⟨v₀_nonzero, ?_⟩
  have hx : v₀ ∈ (⨅ j, (tensorRelationEnd M
      (piRelationPair (fun _ : Fin 3 => A) (fun _ => F j))).ker).map
        (piReindexTensorQuotientIso (M := M) e (fun _ : Fin 3 => A)).toLinearMap :=
    ⟨w₂, third_tensor_class_simultaneous_kernel, rfl⟩
  simpa only [piReindexTensorSimultaneousKernel_image] using hx

end MathlibExtTest.NonflatSimultaneousRelationKernel
