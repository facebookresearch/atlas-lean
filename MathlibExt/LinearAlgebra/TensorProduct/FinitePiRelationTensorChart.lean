/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Quotient.PiRelationQuotientChart
public import MathlibExt.LinearAlgebra.Quotient.RelationPresentationCoefficientMaps
public import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# Actual finite indexed tensor relation charts

Only finite tensor/Pi interchange is asserted. The original dependent quotient chart and native tensor quotient equivalences retain the original coefficient images and coupled End actions.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open scoped TensorProduct

universe uR uI vM vP vN

namespace MathlibExt.PiRelationCoefficient

open FiniteRelationCoefficient

variable {R : Type uR} [CommRing R] {I : Type uI} [Finite I]
variable {M : Type vM} [AddCommGroup M] [Module R M]
variable {P : I → Type vP} [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
variable {N : I → Type vN} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]

/-- **Finite indexed chart of the original tensor relation quotients.**

Let R be commutative, I finite, M,P_i,N_i be R-modules and A_i:P_i→_R N_i. Put J_i=range(1_M⊗(range
A_i).subtype), Q_i=(M⊗_R N_i)/J_i and Q_Π=(M⊗_RΠ_i N_i)/range(1_M⊗(range A_Π).subtype). The index,
ring and module carrier universes are independent.

c_{M,Π}:Q_Π≃_RΠ_i Q_i uses the original quotient chart, native tensorQuotientEquiv and native finite
piRight.

Finite I is used only for the tensor/Pi interchange. No infinite interchange or coefficient flatness
is assumed.

Source: derived here.
-/
def finitePiTensorQuotientChart (M : Type vM) [AddCommGroup M] [Module R M]
    (A : ∀ i, P i →ₗ[R] N i) :
    ((M ⊗[R] (∀ i, N i)) ⧸
      TensorCoefficientQuotient.coefficientRange M (LinearMap.range (LinearMap.piMap A))) ≃ₗ[R]
      ∀ i, (M ⊗[R] N i) ⧸ TensorCoefficientQuotient.coefficientRange M (LinearMap.range (A i)) := by
  classical
  letI : Fintype I := Fintype.ofFinite I
  exact (TensorProduct.tensorQuotientEquiv M (LinearMap.range (LinearMap.piMap A))).symm ≪≫ₗ
    (piRelationQuotientChart A).lTensor M ≪≫ₗ
    TensorProduct.piRight R R M (fun i => N i ⧸ LinearMap.range (A i)) ≪≫ₗ
    LinearEquiv.piCongrRight (fun i => TensorProduct.tensorQuotientEquiv M (LinearMap.range (A i)))

/-- **Finite tensor quotient chart retains original pure tensor components.**

Let R be commutative, I finite, M,P_i,N_i be R-modules and A_i:P_i→_R N_i. Put J_i=range(1_M⊗(range
A_i).subtype), Q_i=(M⊗_R N_i)/J_i and Q_Π=(M⊗_RΠ_i N_i)/range(1_M⊗(range A_Π).subtype). The index,
ring and module carrier universes are independent. Fix m∈M and n∈Π_i N_i.

c_{M,Π}([m⊗n])_i=[m⊗n_i].

Source: derived here.
-/
@[simp]
theorem finitePiTensorQuotientChart_mk_tmul (A : ∀ i, P i →ₗ[R] N i)
    (m : M) (n : ∀ i, N i) :
    finitePiTensorQuotientChart M A (Submodule.Quotient.mk (m ⊗ₜ[R] n)) =
      fun i => Submodule.Quotient.mk (m ⊗ₜ[R] n i) := by
  classical
  funext i
  simp only [finitePiTensorQuotientChart, LinearEquiv.trans_apply,
    TensorProduct.tensorQuotientEquiv_symm_apply_tmul_mk, LinearEquiv.lTensor_tmul,
    piRelationQuotientChart_mk, TensorProduct.piRight_apply, TensorProduct.piRightHom_tmul,
    LinearEquiv.piCongrRight_apply, TensorProduct.tensorQuotientEquiv_apply_tmul_mk]

/-- **Finite tensor chart intertwines actual coupled relation actions.**

Let R be commutative, I finite, M,P_i,N_i be R-modules and A_i:P_i→_R N_i. Put J_i=range(1_M⊗(range
A_i).subtype), Q_i=(M⊗_R N_i)/J_i and Q_Π=(M⊗_RΠ_i N_i)/range(1_M⊗(range A_Π).subtype). The index,
ring and module carrier universes are independent. Let x_i∈relationEndPairs(A_i),
T_i=tensorRelationEnd M x_i and T_Π=tensorRelationEnd M Φ(x).

c_{M,Π}∘T_Π=(Π_i T_i)∘c_{M,Π}. These actions are on the actual coefficient-range quotients.

Source: derived here.
-/
theorem finitePiTensorQuotientChart_action (A : ∀ i, P i →ₗ[R] N i)
    (x : ∀ i, relationEndPairs (A i)) :
    (finitePiTensorQuotientChart M A).toLinearMap.comp
        (tensorRelationEnd M (piRelationPair A x)) =
      (LinearMap.piMap (fun i => tensorRelationEnd M (x i))).comp
        (finitePiTensorQuotientChart M A).toLinearMap := by
  let F := (finitePiTensorQuotientChart M A).toLinearMap.comp
    (tensorRelationEnd M (piRelationPair A x))
  let G := (LinearMap.piMap (fun i => tensorRelationEnd M (x i))).comp
    (finitePiTensorQuotientChart M A).toLinearMap
  let J := TensorCoefficientQuotient.coefficientRange M (LinearMap.range (LinearMap.piMap A))
  have h : F.comp J.mkQ = G.comp J.mkQ := by
    apply TensorProduct.ext
    apply LinearMap.ext
    intro m
    apply LinearMap.ext
    intro n
    funext i
    simp only [F, G, LinearMap.comp_apply, Submodule.mkQ_apply,
      LinearEquiv.coe_toLinearMap, tensorRelationEnd_mk, LinearMap.lTensor_tmul,
      finitePiTensorQuotientChart_mk_tmul, piRelationPair_coefficient]
    rfl
  apply LinearMap.ext
  intro q
  obtain ⟨t, rfl⟩ := J.mkQ_surjective q
  exact LinearMap.congr_fun h t

end MathlibExt.PiRelationCoefficient
