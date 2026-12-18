/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.TensorProduct.PiBijectiveRelationTensorKernelTransport

/-!
# Original component charts commute with bijective reindexing

The earned quotient and kernel charts retain every original component after
the index change. The tensor component chart uses finite native tensor/Pi
interchange only where that finite hypothesis belongs.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open scoped TensorProduct

universe uR uI uK vM vP vN

namespace MathlibExt.PiRelationReindex

open FiniteRelationCoefficient PiRelationCoefficient

variable {R : Type uR} [CommRing R] {I : Type uI} {K : Type uK}
variable {M : Type vM} [AddCommGroup M] [Module R M]
variable {P : I → Type vP} [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
variable {N : I → Type vN} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]

/-- **Original quotient component charts retain the bijective index map.**
**Local data.** Let \(R\) be commutative, \(P_i,N_i\) be \(R\)-modules, \(A_i:P_i\to_R N_i\), and
\(e:K\simeq I\). Put \(C_I=(\prod_iN_i)/\operatorname{range} A_\Pi\) and let \(C_K\) be its original
reindexed quotient.

For \(e:K\simeq I\), \(A_i:P_i\to_R N_i\), and
\(C_i=N_i/\operatorname{range} A_i\), let \(c_I,c_K\) be the earned original
Pi quotient charts. Then \(c_K\bar\rho_e=\rho_e^{C_i}c_I\), with actual
original quotient classes in each component.

Source: derived here.
-/
theorem piReindexRelationQuotientIso_component_chart (e : K ≃ I)
    (A : ∀ i, P i →ₗ[R] N i) :
    (piRelationQuotientChart (fun k => A (e k))).toLinearMap.comp
        (piReindexRelationQuotientIso e A).toLinearMap =
      (originalPiReindex (R := R) (fun i => N i ⧸ LinearMap.range (A i)) e).toLinearMap.comp
        (piRelationQuotientChart A).toLinearMap := by
  apply LinearMap.ext
  intro q
  obtain ⟨n, rfl⟩ := (LinearMap.range (LinearMap.piMap A)).mkQ_surjective q
  funext k
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    piReindexRelationQuotientIso_mk, piRelationQuotientChart_mk, originalPiReindex_apply]

/-- **Actual quotient-kernel charts retain the reindexed component classes.**
**Local data.** Let \(R\) be commutative, \(P_i,N_i\) be \(R\)-modules, \(A_i:P_i\to_R N_i\), and
\(e:K\simeq I\). Put \(C_I=(\prod_iN_i)/\operatorname{range} A_\Pi\) and let \(C_K\) be its original
reindexed quotient. For paired actions \(x_i\), put
\(b_I=\operatorname{relationQuotientEnd}(\Phi(x))\) and let \(b_K\) be its reindexed action.

For original \(A_i\), \(x_i\in\operatorname{relationEndPairs}(A_i)\), and
\(e:K\simeq I\), put \(b_i=\operatorname{relationQuotientEnd}(x_i)\).
The original kernel charts satisfy \(\kappa_K\kappa_e=\rho_e^{\ker b_i}\kappa_I\).
The equation is on the actual kernel subtypes, not a support proxy.

Source: derived here.
-/
theorem piReindexRelationKernelIso_component_chart (e : K ≃ I)
    (A : ∀ i, P i →ₗ[R] N i) (x : ∀ i, relationEndPairs (A i)) :
    (piRelationKernelChart (fun k => A (e k)) (fun k => x (e k))).toLinearMap.comp
        (piReindexRelationKernelIso e A x).toLinearMap =
      (originalPiReindex (R := R) (fun i => (relationQuotientEnd (x i)).ker) e).toLinearMap.comp
        (piRelationKernelChart A x).toLinearMap := by
  apply LinearMap.ext
  intro q
  funext k
  apply Subtype.ext
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    piRelationKernelChart_apply, piReindexRelationKernelIso_value, originalPiReindex_apply] using
    congrFun (LinearMap.congr_fun (piReindexRelationQuotientIso_component_chart e A) q) k

/-- **Finite tensor-kernel charts retain the actual bijective factor transport.**
**Local data.** Let \(R\) be commutative, \(I,K\) finite, \(M,P_i,N_i\) be \(R\)-modules,
\(A_i:P_i\to_R N_i\), \(x_i\in\operatorname{relationEndPairs}(A_i)\), and \(e:K\simeq I\). The
actual tensor quotient is \(Q_I=(M\otimes_R\prod_iN_i)/\operatorname{range}(1_M\otimes
(\operatorname{range} A_\Pi).\mathrm{subtype})\), with its reindexed analogue.

Assume \(I,K\) finite. For the original \(A_i,x_i\), an \(R\)-module \(M\),
and \(e:K\simeq I\), put \(T_i=\operatorname{tensorRelationEnd}(M,x_i)\).
The earned finite tensor kernel charts satisfy
\(\kappa_{M,K}\kappa_{M,e}=\rho_e^{\ker T_i}\kappa_{M,I}\).

Source: derived here.
-/
theorem piReindexTensorKernelIso_component_chart [Finite I] [Finite K]
    (e : K ≃ I) (A : ∀ i, P i →ₗ[R] N i) (x : ∀ i, relationEndPairs (A i)) :
    (finitePiTensorKernelChart (M := M) (fun k => A (e k))
      (fun k => x (e k))).toLinearMap.comp
        (piReindexTensorKernelIso (M := M) e A x).toLinearMap =
      (originalPiReindex (R := R) (fun i => (tensorRelationEnd M (x i)).ker) e).toLinearMap.comp
        (finitePiTensorKernelChart (M := M) A x).toLinearMap := by
  apply LinearMap.ext
  intro q
  funext k
  apply Subtype.ext
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    finitePiTensorKernelChart_apply, piReindexTensorKernelIso_value, originalPiReindex_apply] using
    congrFun (LinearMap.congr_fun (piReindexTensorQuotientIso_finite_chart (M := M) e A) q) k

end MathlibExt.PiRelationReindex
