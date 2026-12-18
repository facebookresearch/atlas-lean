/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.TensorProduct.PiBijectiveRelationTensorReindex
public import MathlibExt.LinearAlgebra.Quotient.PiBijectiveRelationReindexCoherence

/-!
# Coherence of original tensor quotient reindexings

The actual inverse, identity and composition maps retain original tensor
representatives. Tensor induction proves these equalities on the original
coefficient-range quotients without exchanging an infinite product with tensor.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open scoped TensorProduct

universe uR uI uK uH vM vP vN

namespace MathlibExt.PiRelationReindex

open FiniteRelationCoefficient PiRelationCoefficient

variable {R : Type uR} [CommRing R] {I : Type uI} {K : Type uK} {H : Type uH}
variable {M : Type vM} [AddCommGroup M] [Module R M]
variable {P : I → Type vP} [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
variable {N : I → Type vN} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]

/-- **Actual inverse tensor transport retains a pure tensor class.**
**Local data.** Let \(R\) be commutative, \(M,P_i,N_i\) be \(R\)-modules, \(A_i:P_i\to_R N_i\), and
\(e:K\simeq I\). Put \(J_I=\operatorname{range}(1_M\otimes (\operatorname{range}
A_\Pi).\mathrm{subtype})\), \(Q_I=(M\otimes_R\prod_iN_i)/J_I\), with analogous reindexed
\(J_K,Q_K\).

For \(e:K\simeq I\), \(A_i:P_i\to_R N_i\), an \(R\)-module \(M\),
\(m\in M\), and \(n\in\prod_kN_{e(k)}\), the original tensor quotient map obeys
\(\rho_{M,e}^{-1}([m\otimes n])=[m\otimes(\rho_e^N)^{-1}(n)]\).

Source: derived here.
-/
@[simp]
theorem piReindexTensorQuotientIso_symm_mk_tmul (e : K ≃ I)
    (A : ∀ i, P i →ₗ[R] N i) (m : M) (n : ∀ k, N (e k)) :
    (piReindexTensorQuotientIso (M := M) e A).symm
        (Submodule.Quotient.mk (m ⊗ₜ[R] n)) =
      Submodule.Quotient.mk (m ⊗ₜ[R] (originalPiReindex (R := R) N e).symm n) := by
  apply (piReindexTensorQuotientIso (M := M) e A).injective
  simp only [LinearEquiv.apply_symm_apply, piReindexTensorQuotientIso_mk_tmul,
    LinearEquiv.apply_symm_apply]

/-- **Identity reindexing retains the original tensor quotient.**
**Local data.** Let \(R\) be commutative, \(M,P_i,N_i\) be \(R\)-modules, \(A_i:P_i\to_R N_i\), and
\(e:K\simeq I\). Put \(J_I=\operatorname{range}(1_M\otimes (\operatorname{range}
A_\Pi).\mathrm{subtype})\), \(Q_I=(M\otimes_R\prod_iN_i)/J_I\), with analogous reindexed
\(J_K,Q_K\).

Let \(Q_I=(M\otimes_R\prod_iN_i)/J_I\), where
\(J_I=\operatorname{range}(1_M\otimes(\operatorname{range} A_\Pi).\mathrm{subtype})\).
Then \(\rho_{M,\mathrm{id}}=\mathrm{id}_{Q_I}\) on the original coefficient-range quotient.

Source: derived here.
-/
@[simp]
theorem piReindexTensorQuotientIso_refl (A : ∀ i, P i →ₗ[R] N i) :
    piReindexTensorQuotientIso (M := M) (Equiv.refl I) A =
      LinearEquiv.refl R ((M ⊗[R] (∀ i, N i)) ⧸
        TensorCoefficientQuotient.coefficientRange M (LinearMap.range (LinearMap.piMap A))) := by
  apply LinearEquiv.ext
  intro q
  obtain ⟨t, rfl⟩ :=
    (TensorCoefficientQuotient.coefficientRange M
      (LinearMap.range (LinearMap.piMap A))).mkQ_surjective q
  induction t using TensorProduct.induction_on with
  | zero => simp only [Submodule.Quotient.mk_zero, map_zero]
  | tmul m n =>
      simp only [piReindexTensorQuotientIso_mk_tmul, originalPiReindex_refl] <;> rfl
  | add a b ha hb =>
      simp only [Submodule.Quotient.mk_add, map_add, ha, hb]

/-- **Composition of actual tensor quotient reindexings.**
**Local data.** Let \(R\) be commutative, \(M,P_i,N_i\) be \(R\)-modules, \(A_i:P_i\to_R N_i\), and
\(e:K\simeq I\). Put \(J_I=\operatorname{range}(1_M\otimes (\operatorname{range}
A_\Pi).\mathrm{subtype})\), \(Q_I=(M\otimes_R\prod_iN_i)/J_I\), with analogous reindexed
\(J_K,Q_K\).

For \(e:K\simeq I\), \(f:H\simeq K\), \(M\), and the original presentations,
the maps satisfy \(\rho_{M,e};\rho_{M,f}=\rho_{M,f;e}\) on the actual
coefficient-range quotients. The proof uses original tensor representatives.

Source: derived here.
-/
theorem piReindexTensorQuotientIso_trans (e : K ≃ I) (f : H ≃ K)
    (A : ∀ i, P i →ₗ[R] N i) :
    (piReindexTensorQuotientIso (M := M) e A).trans
        (piReindexTensorQuotientIso (M := M) f (fun k => A (e k))) =
      piReindexTensorQuotientIso (M := M) (f.trans e) A := by
  apply LinearEquiv.ext
  intro q
  obtain ⟨t, rfl⟩ :=
    (TensorCoefficientQuotient.coefficientRange M
      (LinearMap.range (LinearMap.piMap A))).mkQ_surjective q
  induction t using TensorProduct.induction_on with
  | zero => simp only [Submodule.Quotient.mk_zero, map_zero]
  | tmul m n =>
      simp only [LinearEquiv.trans_apply, piReindexTensorQuotientIso_mk_tmul] <;> rfl
  | add a b ha hb =>
      simp only [Submodule.Quotient.mk_add, map_add, ha, hb]

end MathlibExt.PiRelationReindex
