/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.TensorProduct.FinitePiRelationTensorKernels
public import MathlibExt.LinearAlgebra.Quotient.PiRelationPresentationNaturality

/-!
# Original finite tensor presentation naturality

The finite tensor quotient charts commute with actual presentation maps and retain pure tensor representatives. No tensor exactness, split presentation or flatness premise is introduced.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open scoped TensorProduct

universe uR uI vM vP vQ vN vL

namespace MathlibExt.PiRelationCoefficient

open FiniteRelationCoefficient

variable {R : Type uR} [CommRing R] {I : Type uI} [Finite I]
variable {M : Type vM} [AddCommGroup M] [Module R M]
variable {P : I → Type vP} [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
variable {Q : I → Type vQ} [∀ i, AddCommGroup (Q i)] [∀ i, Module R (Q i)]
variable {N : I → Type vN} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
variable {L : I → Type vL} [∀ i, AddCommGroup (L i)] [∀ i, Module R (L i)]

/-- **Original tensor presentation map retains its actual pure tensor class.**

Let R be commutative, I an index type, A_i:P_i→_R N_i, B_i:Q_i→_R L_i, f_i:P_i→_R Q_i and g_i:N_i→_R
L_i, with h_i:g_i∘A_i=B_i∘f_i. Put c_A=piRelationQuotientChart A and c_B=piRelationQuotientChart B.
Let bar g_i=presentationQuotientMap A_i B_i f_i g_i h_i, and bar g_Π be the same native constructor
on the indexed maps and the earned indexed square. Assume I finite and fix an R-module M. Let
Q_{M,A_i}=(M⊗_R N_i)/range(1_M⊗(range A_i).subtype), with analogous B and indexed quotients. Let T_g
be the actual tensorPresentationMap on these original quotients, and c_{M,A},c_{M,B} the
finitePiTensorQuotientChart maps. Fix m∈M and n_i∈N_i.

T_{g_i}([m⊗n_i])=[m⊗g_i(n_i)] on the original coefficient-range quotients.

Source: derived here.
-/
theorem tensorPresentationMap_mk_tmul (A : ∀ i, P i →ₗ[R] N i)
    (B : ∀ i, Q i →ₗ[R] L i) (f : ∀ i, P i →ₗ[R] Q i)
    (g : ∀ i, N i →ₗ[R] L i) (h : ∀ i, (g i).comp (A i) = (B i).comp (f i))
    (i : I) (m : M) (n : N i) :
    tensorPresentationMap M (A i) (B i) (f i) (g i) (h i)
      (Submodule.Quotient.mk (m ⊗ₜ[R] n)) = Submodule.Quotient.mk (m ⊗ₜ[R] g i n) := by
  simp only [tensorPresentationMap, TensorCoefficientQuotient.coefficientQuotientMap_mk, LinearMap.lTensor_tmul]

/-- **Finite indexed tensor charts retain all original presentation maps.**

Let R be commutative, I an index type, A_i:P_i→_R N_i, B_i:Q_i→_R L_i, f_i:P_i→_R Q_i and g_i:N_i→_R
L_i, with h_i:g_i∘A_i=B_i∘f_i. Put c_A=piRelationQuotientChart A and c_B=piRelationQuotientChart B.
Let bar g_i=presentationQuotientMap A_i B_i f_i g_i h_i, and bar g_Π be the same native constructor
on the indexed maps and the earned indexed square. Assume I finite and fix an R-module M. Let
Q_{M,A_i}=(M⊗_R N_i)/range(1_M⊗(range A_i).subtype), with analogous B and indexed quotients. Let T_g
be the actual tensorPresentationMap on these original quotients, and c_{M,A},c_{M,B} the
finitePiTensorQuotientChart maps.

c_{M,B}∘T_{g_Π}=(Π_i T_{g_i})∘c_{M,A}. Only finite native tensor/Pi interchange is used.

Source: derived here.
-/
theorem finitePiTensorQuotientChart_naturality (A : ∀ i, P i →ₗ[R] N i)
    (B : ∀ i, Q i →ₗ[R] L i) (f : ∀ i, P i →ₗ[R] Q i)
    (g : ∀ i, N i →ₗ[R] L i) (h : ∀ i, (g i).comp (A i) = (B i).comp (f i)) :
    (finitePiTensorQuotientChart M B).toLinearMap.comp
      (tensorPresentationMap M (LinearMap.piMap A) (LinearMap.piMap B)
        (LinearMap.piMap f) (LinearMap.piMap g) (piPresentation_square A B f g h)) =
    (LinearMap.piMap (fun i =>
      tensorPresentationMap M (A i) (B i) (f i) (g i) (h i))).comp
        (finitePiTensorQuotientChart M A).toLinearMap := by
  let F := (finitePiTensorQuotientChart M B).toLinearMap.comp
    (tensorPresentationMap M (LinearMap.piMap A) (LinearMap.piMap B)
      (LinearMap.piMap f) (LinearMap.piMap g) (piPresentation_square A B f g h))
  let G := (LinearMap.piMap (fun i =>
    tensorPresentationMap M (A i) (B i) (f i) (g i) (h i))).comp
      (finitePiTensorQuotientChart M A).toLinearMap
  let J := TensorCoefficientQuotient.coefficientRange M (LinearMap.range (LinearMap.piMap A))
  have hFG : F.comp J.mkQ = G.comp J.mkQ := by
    apply TensorProduct.ext
    apply LinearMap.ext
    intro m
    apply LinearMap.ext
    intro n
    funext i
    simp only [F, G, LinearMap.comp_apply, Submodule.mkQ_apply,
      LinearEquiv.coe_toLinearMap, tensorPresentationMap,
      TensorCoefficientQuotient.coefficientQuotientMap_mk, LinearMap.lTensor_tmul,
      finitePiTensorQuotientChart_mk_tmul]
    rfl
  apply LinearMap.ext
  intro q
  obtain ⟨t, rfl⟩ := J.mkQ_surjective q
  exact LinearMap.congr_fun hFG t

end MathlibExt.PiRelationCoefficient
