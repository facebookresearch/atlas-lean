/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.TensorProduct.FinitePiRelationTensorNaturality

/-!
# Actual indexed relation and finite tensor restriction

Arbitrary maps of finite index sets retain the original presentation squares, quotient classes and pure tensor classes. The maps are not assumed monic, epic or invertible.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open scoped TensorProduct

universe uR uI uK vM vP vN

namespace MathlibExt.PiRelationCoefficient

open FiniteRelationCoefficient

variable {R : Type uR} [CommRing R] {I : Type uI} {K : Type uK}
variable {M : Type vM} [AddCommGroup M] [Module R M]
variable {P : I → Type vP} [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
variable {N : I → Type vN} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]

/-- **Actual index restriction preserves the original presentation square.**

Let R be commutative, I,K index types, r:K→I, A_i:P_i→_R N_i and π_r(n)_k=n_{r(k)} on the original
dependent products. The restricted presentation has components A_{r(k)}; q_r is its actual induced
quotient map.

π_r^N∘A_Π=A_{r,Π}∘π_r^P. No injectivity or surjectivity of r is assumed.

Source: derived here.
-/
theorem piIndexPresentation_square (r : K → I) (A : ∀ i, P i →ₗ[R] N i) :
    (LinearMap.pi (fun k => LinearMap.proj (r k))).comp (LinearMap.piMap A) =
      (LinearMap.piMap (fun k => A (r k))).comp
        (LinearMap.pi (fun k => LinearMap.proj (r k))) := by
  apply LinearMap.ext
  intro p
  funext k
  rfl

/-- **Original quotient map of actual index restriction.**

Let R be commutative, I,K index types, r:K→I, A_i:P_i→_R N_i and π_r(n)_k=n_{r(k)} on the original
dependent products. The restricted presentation has components A_{r(k)}; q_r is its actual induced
quotient map.

q_r:C_Π→_R C_{r,Π} is the native presentationQuotientMap of the two coordinate restrictions and
their proved square.

Source: derived here.
-/
def piRelationIndexMap (r : K → I) (A : ∀ i, P i →ₗ[R] N i) :
    ((∀ i, N i) ⧸ LinearMap.range (LinearMap.piMap A)) →ₗ[R]
      ((∀ k, N (r k)) ⧸ LinearMap.range (LinearMap.piMap (fun k => A (r k)))) :=
  presentationQuotientMap (LinearMap.piMap A) (LinearMap.piMap (fun k => A (r k)))
    (LinearMap.pi (fun k => LinearMap.proj (r k)))
    (LinearMap.pi (fun k => LinearMap.proj (r k))) (piIndexPresentation_square r A)

/-- **Original quotient chart reads each selected actual factor.**

Let R be commutative, I,K index types, r:K→I, A_i:P_i→_R N_i and π_r(n)_k=n_{r(k)} on the original
dependent products. The restricted presentation has components A_{r(k)}; q_r is its actual induced
quotient map.

For q∈C_Π, c_{r,Π}(q_r(q))_k=c_Π(q)_{r(k)}.

Source: derived here.
-/
theorem piRelationIndexMap_chart (r : K → I) (A : ∀ i, P i →ₗ[R] N i)
    (q : (∀ i, N i) ⧸ LinearMap.range (LinearMap.piMap A)) (k : K) :
    piRelationQuotientChart (fun k => A (r k)) (piRelationIndexMap r A q) k =
      piRelationQuotientChart A q (r k) := by
  obtain ⟨n, rfl⟩ := (LinearMap.range (LinearMap.piMap A)).mkQ_surjective q
  simp only [piRelationIndexMap, presentationQuotientMap_mk, piRelationQuotientChart_mk]
  rfl

/-- **Actual finite tensor quotient map of index restriction.**

Let R be commutative, I,K index types, r:K→I, A_i:P_i→_R N_i and π_r(n)_k=n_{r(k)} on the original
dependent products. The restricted presentation has components A_{r(k)}; q_r is its actual induced
quotient map. Assume I,K finite and fix an R-module M. The original tensor quotients use
J=range(1_M⊗range(A_Π).subtype).

T_{q_r}:Q_{M,Π}→_R Q_{M,r,Π} is the actual tensorPresentationMap of the original coordinate
restriction square.

Source: derived here.
-/
def finitePiTensorIndexMap [Finite I] [Finite K]
    (r : K → I) (A : ∀ i, P i →ₗ[R] N i) :
    ((M ⊗[R] (∀ i, N i)) ⧸
      TensorCoefficientQuotient.coefficientRange M (LinearMap.range (LinearMap.piMap A))) →ₗ[R]
    ((M ⊗[R] (∀ k, N (r k))) ⧸
      TensorCoefficientQuotient.coefficientRange M
        (LinearMap.range (LinearMap.piMap (fun k => A (r k))))) :=
  tensorPresentationMap M (LinearMap.piMap A) (LinearMap.piMap (fun k => A (r k)))
    (LinearMap.pi (fun k => LinearMap.proj (r k)))
    (LinearMap.pi (fun k => LinearMap.proj (r k))) (piIndexPresentation_square r A)

/-- **Actual finite tensor index map retains original pure tensor restriction.**

Let R be commutative, I,K index types, r:K→I, A_i:P_i→_R N_i and π_r(n)_k=n_{r(k)} on the original
dependent products. The restricted presentation has components A_{r(k)}; q_r is its actual induced
quotient map. Assume I,K finite, fix m∈M and n∈Π_i N_i, and use the original coefficient-range
quotients.

T_{q_r}([m⊗n])=[m⊗(n_{r(k)})_k].

Source: derived here.
-/
@[simp]
theorem finitePiTensorIndexMap_mk_tmul [Finite I] [Finite K]
    (r : K → I) (A : ∀ i, P i →ₗ[R] N i) (m : M) (n : ∀ i, N i) :
    finitePiTensorIndexMap (M := M) r A (Submodule.Quotient.mk (m ⊗ₜ[R] n)) =
      Submodule.Quotient.mk (m ⊗ₜ[R] (fun k => n (r k))) := by
  simp only [finitePiTensorIndexMap, tensorPresentationMap,
    TensorCoefficientQuotient.coefficientQuotientMap_mk, LinearMap.lTensor_tmul]
  rfl

end MathlibExt.PiRelationCoefficient
