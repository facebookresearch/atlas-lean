/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Quotient.PiBijectiveRelationReindexCoherence
public import MathlibExt.LinearAlgebra.TensorProduct.FinitePiRelationKernelNaturality

/-!
# Original presentation and kernel naturality of bijective reindexing

The original component presentation maps are transported through the same
native dependent-Pi bijection. Their quotient maps and actual coupled-kernel
restrictions commute with the earned reindexing isomorphisms.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uI uK vP vQ vN vL

namespace MathlibExt.PiRelationReindex

open FiniteRelationCoefficient PiRelationCoefficient ProductRelationCoefficient

variable {R : Type uR} [CommRing R] {I : Type uI} {K : Type uK}
variable {P : I → Type vP} [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
variable {Q : I → Type vQ} [∀ i, AddCommGroup (Q i)] [∀ i, Module R (Q i)]
variable {N : I → Type vN} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
variable {L : I → Type vL} [∀ i, AddCommGroup (L i)] [∀ i, Module R (L i)]

/-- **Original component maps commute with native bijective transport.**
**Local data.** Let \(R\) be commutative, \(I,K\) index types, \(N_i,L_i\) be \(R\)-modules,
\(g_i:N_i\to_R L_i\), and \(e:K\simeq I\).

Let \(e:K\simeq I\), \(R\) be commutative and \(g_i:N_i\to_R L_i\) maps
of \(R\)-modules. The original dependent products satisfy
\(\rho_e^L(\prod_i g_i)=(\prod_k g_{e(k)})\rho_e^N\).

Source: derived here.
-/
theorem originalPiReindex_component_map (e : K ≃ I) (g : ∀ i, N i →ₗ[R] L i) :
    (originalPiReindex (R := R) L e).toLinearMap.comp (LinearMap.piMap g) =
      (LinearMap.piMap (fun k => g (e k))).comp
        (originalPiReindex (R := R) N e).toLinearMap := by
  apply LinearMap.ext
  intro n
  funext k
  rfl

/-- **Original quotient presentation maps commute with bijective reindexing.**
**Local data.** Let \(R\) be commutative, \(e:K\simeq I\), \(A_i:P_i\to_R N_i\), \(B_i:Q_i\to_R
L_i\), and \(g_i A_i=B_i f_i\). All displayed maps use those original presentations.

Let \(A_i:P_i\to_R N_i\), \(B_i:Q_i\to_R L_i\), and \(f_i,g_i\) obey
\(g_i A_i=B_i f_i\). For \(e:K\simeq I\), denote by \(\bar g_I,\bar g_K\)
the actual indexed and reindexed presentationQuotientMap constructions.
Then \(\bar\rho_e^B\bar g_I=\bar g_K\bar\rho_e^A\) on the original quotients.

Source: derived here.
-/
theorem piReindexRelationQuotientIso_naturality (e : K ≃ I)
    (A : ∀ i, P i →ₗ[R] N i) (B : ∀ i, Q i →ₗ[R] L i)
    (f : ∀ i, P i →ₗ[R] Q i) (g : ∀ i, N i →ₗ[R] L i)
    (h : ∀ i, (g i).comp (A i) = (B i).comp (f i)) :
    (piReindexRelationQuotientIso e B).toLinearMap.comp
      (presentationQuotientMap (LinearMap.piMap A) (LinearMap.piMap B)
        (LinearMap.piMap f) (LinearMap.piMap g) (piPresentation_square A B f g h)) =
    (presentationQuotientMap (LinearMap.piMap (fun k => A (e k)))
      (LinearMap.piMap (fun k => B (e k)))
      (LinearMap.piMap (fun k => f (e k))) (LinearMap.piMap (fun k => g (e k)))
      (piPresentation_square (fun k => A (e k)) (fun k => B (e k))
        (fun k => f (e k)) (fun k => g (e k)) (fun k => h (e k)))).comp
      (piReindexRelationQuotientIso e A).toLinearMap := by
  apply LinearMap.ext
  intro q
  obtain ⟨n, rfl⟩ := (LinearMap.range (LinearMap.piMap A)).mkQ_surjective q
  have hmap := LinearMap.congr_fun (originalPiReindex_component_map e g) n
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    piReindexRelationQuotientIso_mk, presentationQuotientMap_mk, hmap]

/-- **Actual coupled-kernel presentation maps commute with reindexing.**
**Local data.** Let \(R\) be commutative, \(e:K\simeq I\), \(A_i:P_i\to_R N_i\), \(B_i:Q_i\to_R
L_i\), and \(g_i A_i=B_i f_i\). All displayed maps use those original presentations. Let \(x_i,y_i\)
be the original paired actions and assume \(g_i b_{x_i}=b_{y_i}g_i\).

For the same presentations and maps, fix \(x_i\in\operatorname{relationEndPairs}(A_i)\),
\(y_i\in\operatorname{relationEndPairs}(B_i)\), and assume
\(g_i b_{x_i}=b_{y_i}g_i\). Let \(K_{g,I},K_{g,K}\) be the actual
presentationCoefficientKernelMap restrictions. Then the earned reindexing
kernel maps satisfy \(\kappa_e^B K_{g,I}=K_{g,K}\kappa_e^A\).

Source: derived here.
-/
theorem piReindexRelationKernelIso_naturality (e : K ≃ I)
    (A : ∀ i, P i →ₗ[R] N i) (B : ∀ i, Q i →ₗ[R] L i)
    (f : ∀ i, P i →ₗ[R] Q i) (g : ∀ i, N i →ₗ[R] L i)
    (h : ∀ i, (g i).comp (A i) = (B i).comp (f i))
    (x : ∀ i, relationEndPairs (A i)) (y : ∀ i, relationEndPairs (B i))
    (hg : ∀ i, (g i).comp (coefficientEnd (x i)) = (coefficientEnd (y i)).comp (g i)) :
    (piReindexRelationKernelIso e B y).toLinearMap.comp
      (presentationCoefficientKernelMap (LinearMap.piMap A) (LinearMap.piMap B)
        (LinearMap.piMap f) (LinearMap.piMap g) (piPresentation_square A B f g h)
        (piRelationPair A x) (piRelationPair B y) (piCoefficient_square A B g x y hg)) =
    (presentationCoefficientKernelMap
      (LinearMap.piMap (fun k => A (e k))) (LinearMap.piMap (fun k => B (e k)))
      (LinearMap.piMap (fun k => f (e k))) (LinearMap.piMap (fun k => g (e k)))
      (piPresentation_square (fun k => A (e k)) (fun k => B (e k))
        (fun k => f (e k)) (fun k => g (e k)) (fun k => h (e k)))
      (piRelationPair (fun k => A (e k)) (fun k => x (e k)))
      (piRelationPair (fun k => B (e k)) (fun k => y (e k)))
      (piCoefficient_square (fun k => A (e k)) (fun k => B (e k))
        (fun k => g (e k)) (fun k => x (e k)) (fun k => y (e k))
        (fun k => hg (e k)))).comp (piReindexRelationKernelIso e A x).toLinearMap := by
  apply LinearMap.ext
  intro q
  apply Subtype.ext
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    piReindexRelationKernelIso_value, presentationCoefficientKernelMap_value] using
    LinearMap.congr_fun (piReindexRelationQuotientIso_naturality e A B f g h) q

end MathlibExt.PiRelationReindex
