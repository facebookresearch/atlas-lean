/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Quotient.PiRelationQuotientChart

/-!
# Original relation quotients under bijective index transport

Native dependent-Pi reindexing carries the original relation image to the
reindexed relation image. The native quotient equivalence therefore preserves
the actual original quotient classes and coupled coefficient End actions.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uI uK vP vN

namespace MathlibExt.PiRelationReindex

open FiniteRelationCoefficient PiRelationCoefficient

variable {R : Type uR} [Ring R] {I : Type uI} {K : Type uK}
variable {P : I → Type vP} [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
variable {N : I → Type vN} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]

/-- **Native bijective reindexing of the original dependent product.**
Let \(R\) be a ring, \(I,K\) index types, \(N_i\) be \(R\)-modules and
\(e:K\simeq I\). The native linear equivalence is
\(\rho_e:\prod_iN_i\simeq_R\prod_kN_{e(k)}\).

Source: derived here.
-/
def originalPiReindex (N : I → Type vN) [∀ i, AddCommGroup (N i)]
    [∀ i, Module R (N i)] (e : K ≃ I) :
    (∀ i, N i) ≃ₗ[R] ∀ k, N (e k) :=
  (LinearEquiv.piCongrLeft R N e).symm

/-- **Original coordinate of a bijective reindexing.**
**Local data.** Let \(R\) be a ring, \(N_i\) be \(R\)-modules, and \(e:K\simeq I\) be a bijection.

For \(e:K\simeq I\), \(n\in\prod_iN_i\) and \(k\in K\),
\(\rho_e(n)_k=n_{e(k)}\) in the original factor \(N_{e(k)}\).

Source: derived here.
-/
@[simp]
theorem originalPiReindex_apply (e : K ≃ I) (n : ∀ i, N i) (k : K) :
    originalPiReindex (R := R) N e n k = n (e k) := rfl

/-- **Bijective reindexing preserves the original presentation square.**
**Local data.** Let \(R\) be a ring, \(P_i,N_i\) be \(R\)-modules, \(A_i:P_i\to_R N_i\), and
\(e:K\simeq I\). Put \(C_I=(\prod_iN_i)/\operatorname{range} A_\Pi\) and let \(C_K\) be its original
reindexed quotient.

For \(A_i:P_i\to_R N_i\) and \(e:K\simeq I\), put
\(A_\Pi=\prod_iA_i\) and \(A_{e,\Pi}=\prod_kA_{e(k)}\). Then
\(\rho_e^N A_\Pi=A_{e,\Pi}\rho_e^P\) on the original modules.

Source: derived here.
-/
theorem originalPiReindex_presentation_square (e : K ≃ I)
    (A : ∀ i, P i →ₗ[R] N i) :
    (originalPiReindex (R := R) N e).toLinearMap.comp (LinearMap.piMap A) =
      (LinearMap.piMap (fun k => A (e k))).comp
        (originalPiReindex (R := R) P e).toLinearMap := by
  apply LinearMap.ext
  intro p
  funext k
  rfl

/-- **The original relation image is transported exactly.**
**Local data.** Let \(R\) be a ring, \(N_i\) be \(R\)-modules, and \(e:K\simeq I\) be a bijection.

For the same ring, modules, maps and \(e:K\simeq I\), the original image satisfies
\(\rho_e^N(\operatorname{range} A_\Pi)=\operatorname{range} A_{e,\Pi}\).
Both inclusions use actual original presentation witnesses and the native
inverse of \(\rho_e^P\).

Source: derived here.
-/
theorem originalPiReindex_relation_range (e : K ≃ I)
    (A : ∀ i, P i →ₗ[R] N i) :
    (LinearMap.range (LinearMap.piMap A)).map
        (originalPiReindex (R := R) N e).toLinearMap =
      LinearMap.range (LinearMap.piMap (fun k => A (e k))) := by
  apply Submodule.ext
  intro n
  constructor
  · rintro ⟨z, ⟨p, rfl⟩, hz⟩
    refine ⟨originalPiReindex (R := R) P e p, ?_⟩
    exact (LinearMap.congr_fun (originalPiReindex_presentation_square e A) p).symm.trans hz
  · rintro ⟨p, hp⟩
    let q := (originalPiReindex (R := R) P e).symm p
    refine ⟨LinearMap.piMap A q, ⟨q, rfl⟩, ?_⟩
    calc
      originalPiReindex (R := R) N e (LinearMap.piMap A q) =
          LinearMap.piMap (fun k => A (e k)) (originalPiReindex (R := R) P e q) :=
        LinearMap.congr_fun (originalPiReindex_presentation_square e A) q
      _ = n := by
        dsimp only [q]
        rw [LinearEquiv.apply_symm_apply, hp]

/-- **Native quotient equivalence of bijective original relation transport.**
**Local data.** Let \(R\) be a ring, \(P_i,N_i\) be \(R\)-modules, \(A_i:P_i\to_R N_i\), and
\(e:K\simeq I\). Put \(C_I=(\prod_iN_i)/\operatorname{range} A_\Pi\) and let \(C_K\) be its original
reindexed quotient.

Let \(C_I=(\prod_iN_i)/\operatorname{range} A_\Pi\) and
\(C_K=(\prod_kN_{e(k)})/\operatorname{range} A_{e,\Pi}\).
The earned relation-image equality gives \(\bar\rho_e:C_I\simeq_R C_K\)
through the native quotient equivalence of \(\rho_e^N\).

Source: derived here.
-/
def piReindexRelationQuotientIso (e : K ≃ I) (A : ∀ i, P i →ₗ[R] N i) :
    ((∀ i, N i) ⧸ LinearMap.range (LinearMap.piMap A)) ≃ₗ[R]
      ((∀ k, N (e k)) ⧸ LinearMap.range (LinearMap.piMap (fun k => A (e k)))) :=
  Submodule.Quotient.equiv _ _ (originalPiReindex (R := R) N e)
    (originalPiReindex_relation_range e A)

/-- **Bijective quotient transport retains every original representative.**
**Local data.** Let \(R\) be a ring, \(P_i,N_i\) be \(R\)-modules, \(A_i:P_i\to_R N_i\), and
\(e:K\simeq I\). Put \(C_I=(\prod_iN_i)/\operatorname{range} A_\Pi\) and let \(C_K\) be its original
reindexed quotient.

For \(e:K\simeq I\), the original presentations and \(n\in\prod_iN_i\),
\(\bar\rho_e([n])=[\rho_e^N(n)]\) in the reindexed original quotient.

Source: derived here.
-/
@[simp]
theorem piReindexRelationQuotientIso_mk (e : K ≃ I)
    (A : ∀ i, P i →ₗ[R] N i) (n : ∀ i, N i) :
    piReindexRelationQuotientIso e A (Submodule.Quotient.mk n) =
      Submodule.Quotient.mk (originalPiReindex (R := R) N e n) := rfl

/-- **Original quotient End actions commute with bijective index transport.**
**Local data.** Let \(R\) be a ring, \(P_i,N_i\) be \(R\)-modules, \(A_i:P_i\to_R N_i\), and
\(e:K\simeq I\). Put \(C_I=(\prod_iN_i)/\operatorname{range} A_\Pi\) and let \(C_K\) be its original
reindexed quotient.

Let \(x_i=(b_i,d_i)\in\operatorname{relationEndPairs}(A_i)\). The actual
indexed pair is \(\Phi(x)\), and the reindexed family is \(x_{e(k)}\).
The original quotient actions satisfy
\(\bar\rho_e\bar b_{\Phi(x)}=\bar b_{\Phi(x\circ e)}\bar\rho_e\).

Source: derived here.
-/
theorem piReindexRelationQuotientIso_action (e : K ≃ I)
    (A : ∀ i, P i →ₗ[R] N i) (x : ∀ i, relationEndPairs (A i)) :
    (piReindexRelationQuotientIso e A).toLinearMap.comp
        (relationQuotientEnd (piRelationPair A x)) =
      (relationQuotientEnd (piRelationPair (fun k => A (e k)) (fun k => x (e k)))).comp
        (piReindexRelationQuotientIso e A).toLinearMap := by
  apply LinearMap.ext
  intro q
  obtain ⟨n, rfl⟩ := (LinearMap.range (LinearMap.piMap A)).mkQ_surjective q
  have hcoef : originalPiReindex (R := R) N e (coefficientEnd (piRelationPair A x) n) =
      coefficientEnd (piRelationPair (fun k => A (e k)) (fun k => x (e k)))
        (originalPiReindex (R := R) N e n) := by
    funext k
    rfl
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    relationQuotientEnd_mk, piReindexRelationQuotientIso_mk, hcoef]

end MathlibExt.PiRelationReindex
