/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Quotient.PiBijectiveRelationNaturality
public import MathlibExt.LinearAlgebra.TensorProduct.PiBijectiveRelationTensorCoherence

/-!
# Original tensor presentation naturality of bijective reindexing

The actual tensor quotient maps retain original pure tensor representatives.
They commute with the earned bijective index transport over a commutative ring,
without coefficient flatness or an infinite tensor/Pi interchange premise.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open scoped TensorProduct

universe uR uI uK vM vP vQ vN vL

namespace MathlibExt.PiRelationReindex

open FiniteRelationCoefficient PiRelationCoefficient ProductRelationCoefficient

variable {R : Type uR} [CommRing R] {I : Type uI} {K : Type uK}
variable {M : Type vM} [AddCommGroup M] [Module R M]
variable {P : I → Type vP} [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
variable {Q : I → Type vQ} [∀ i, AddCommGroup (Q i)] [∀ i, Module R (Q i)]
variable {N : I → Type vN} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
variable {L : I → Type vL} [∀ i, AddCommGroup (L i)] [∀ i, Module R (L i)]

/-- **Actual tensor presentation maps commute with bijective factor transport.**
**Local data.** Let \(R\) be commutative, \(e:K\simeq I\), \(A_i:P_i\to_R N_i\), \(B_i:Q_i\to_R
L_i\), and \(g_i A_i=B_i f_i\). All displayed maps use those original presentations. Fix an
\(R\)-module \(M\); the tensor quotients are by \(\operatorname{range}(1_M\otimes
(\operatorname{range} A_\Pi).\mathrm{subtype})\).

Let \(A_i:P_i\to_R N_i\), \(B_i:Q_i\to_R L_i\), \(g_i A_i=B_i f_i\),
and \(e:K\simeq I\) over a commutative ring \(R\). Fix an \(R\)-module \(M\).
Let \(T_{g,I},T_{g,K}\) be the original tensorPresentationMap constructions on
the indexed coefficient-range quotients. Then
\(\rho_{M,e}^B T_{g,I}=T_{g,K}\rho_{M,e}^A\).

Source: derived here.
-/
theorem piReindexTensorQuotientIso_naturality (e : K ≃ I)
    (A : ∀ i, P i →ₗ[R] N i) (B : ∀ i, Q i →ₗ[R] L i)
    (f : ∀ i, P i →ₗ[R] Q i) (g : ∀ i, N i →ₗ[R] L i)
    (h : ∀ i, (g i).comp (A i) = (B i).comp (f i)) :
    (piReindexTensorQuotientIso (M := M) e B).toLinearMap.comp
      (tensorPresentationMap M (LinearMap.piMap A) (LinearMap.piMap B)
        (LinearMap.piMap f) (LinearMap.piMap g) (piPresentation_square A B f g h)) =
    (tensorPresentationMap M (LinearMap.piMap (fun k => A (e k)))
      (LinearMap.piMap (fun k => B (e k)))
      (LinearMap.piMap (fun k => f (e k))) (LinearMap.piMap (fun k => g (e k)))
      (piPresentation_square (fun k => A (e k)) (fun k => B (e k))
        (fun k => f (e k)) (fun k => g (e k)) (fun k => h (e k)))).comp
      (piReindexTensorQuotientIso (M := M) e A).toLinearMap := by
  let F := (piReindexTensorQuotientIso (M := M) e B).toLinearMap.comp
    (tensorPresentationMap M (LinearMap.piMap A) (LinearMap.piMap B)
      (LinearMap.piMap f) (LinearMap.piMap g) (piPresentation_square A B f g h))
  let G := (tensorPresentationMap M (LinearMap.piMap (fun k => A (e k)))
    (LinearMap.piMap (fun k => B (e k))) (LinearMap.piMap (fun k => f (e k)))
    (LinearMap.piMap (fun k => g (e k)))
    (piPresentation_square (fun k => A (e k)) (fun k => B (e k))
      (fun k => f (e k)) (fun k => g (e k)) (fun k => h (e k)))).comp
      (piReindexTensorQuotientIso (M := M) e A).toLinearMap
  let J := TensorCoefficientQuotient.coefficientRange M (LinearMap.range (LinearMap.piMap A))
  have hFG : F.comp J.mkQ = G.comp J.mkQ := by
    apply TensorProduct.ext
    apply LinearMap.ext
    intro m
    apply LinearMap.ext
    intro n
    have hmap : originalPiReindex (R := R) L e (LinearMap.piMap g n) =
        LinearMap.piMap (fun k => g (e k)) (originalPiReindex (R := R) N e n) :=
      LinearMap.congr_fun (originalPiReindex_component_map e g) n
    simp only [F, G, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      Submodule.mkQ_apply, tensorPresentationMap,
      TensorCoefficientQuotient.coefficientQuotientMap_mk, LinearMap.lTensor_tmul,
      piReindexTensorQuotientIso_mk_tmul, hmap]
  apply LinearMap.ext
  intro q
  obtain ⟨t, rfl⟩ := J.mkQ_surjective q
  exact LinearMap.congr_fun hFG t

end MathlibExt.PiRelationReindex
