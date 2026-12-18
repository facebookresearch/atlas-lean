/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Quotient.PiRelationCoefficientKernels
public import MathlibExt.LinearAlgebra.Quotient.RelationPresentationCoefficientMaps

/-!
# Original indexed presentation and coefficient squares

Pointwise presentation and coefficient squares assemble into the original indexed maps. The native quotient chart retains every actual induced component map.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uI vP vQ vN vL

namespace MathlibExt.PiRelationCoefficient

open FiniteRelationCoefficient

variable {R : Type uR} [CommRing R] {I : Type uI}
variable {P : I → Type vP} [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
variable {Q : I → Type vQ} [∀ i, AddCommGroup (Q i)] [∀ i, Module R (Q i)]
variable {N : I → Type vN} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
variable {L : I → Type vL} [∀ i, AddCommGroup (L i)] [∀ i, Module R (L i)]

/-- **Indexed presentation maps retain the original squares.**

Let R be commutative, I an index type, A_i:P_i→_R N_i, B_i:Q_i→_R L_i, f_i:P_i→_R Q_i and g_i:N_i→_R
L_i, with h_i:g_i∘A_i=B_i∘f_i. Put c_A=piRelationQuotientChart A and c_B=piRelationQuotientChart B.
Let bar g_i=presentationQuotientMap A_i B_i f_i g_i h_i, and bar g_Π be the same native constructor
on the indexed maps and the earned indexed square.

(Π_i g_i)∘(Π_i A_i)=(Π_i B_i)∘(Π_i f_i).

Source: derived here.
-/
theorem piPresentation_square (A : ∀ i, P i →ₗ[R] N i)
    (B : ∀ i, Q i →ₗ[R] L i) (f : ∀ i, P i →ₗ[R] Q i)
    (g : ∀ i, N i →ₗ[R] L i) (h : ∀ i, (g i).comp (A i) = (B i).comp (f i)) :
    (LinearMap.piMap g).comp (LinearMap.piMap A) =
      (LinearMap.piMap B).comp (LinearMap.piMap f) := by
  apply LinearMap.ext
  intro p
  funext i
  exact LinearMap.congr_fun (h i) (p i)

/-- **Indexed original quotient charts are natural in presentation maps.**

Let R be commutative, I an index type, A_i:P_i→_R N_i, B_i:Q_i→_R L_i, f_i:P_i→_R Q_i and g_i:N_i→_R
L_i, with h_i:g_i∘A_i=B_i∘f_i. Put c_A=piRelationQuotientChart A and c_B=piRelationQuotientChart B.
Let bar g_i=presentationQuotientMap A_i B_i f_i g_i h_i, and bar g_Π be the same native constructor
on the indexed maps and the earned indexed square.

c_B∘bar g_Π=(Π_i bar g_i)∘c_A, as an equality on the actual original indexed quotients.

Source: derived here.
-/
theorem piRelationQuotientChart_naturality (A : ∀ i, P i →ₗ[R] N i)
    (B : ∀ i, Q i →ₗ[R] L i) (f : ∀ i, P i →ₗ[R] Q i)
    (g : ∀ i, N i →ₗ[R] L i) (h : ∀ i, (g i).comp (A i) = (B i).comp (f i)) :
    (piRelationQuotientChart B).toLinearMap.comp
      (presentationQuotientMap (LinearMap.piMap A) (LinearMap.piMap B)
        (LinearMap.piMap f) (LinearMap.piMap g) (piPresentation_square A B f g h)) =
    (LinearMap.piMap (fun i => presentationQuotientMap (A i) (B i) (f i) (g i) (h i))).comp
      (piRelationQuotientChart A).toLinearMap := by
  apply LinearMap.ext
  intro q
  obtain ⟨n, rfl⟩ := (LinearMap.range (LinearMap.piMap A)).mkQ_surjective q
  funext i
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    presentationQuotientMap_mk, piRelationQuotientChart_mk]
  rfl

/-- **Presentation coefficients preserve the original indexed coupled End square.**

Let R be commutative, I an index type, A_i:P_i→_R N_i, B_i:Q_i→_R L_i, f_i:P_i→_R Q_i and g_i:N_i→_R
L_i, with h_i:g_i∘A_i=B_i∘f_i. Put c_A=piRelationQuotientChart A and c_B=piRelationQuotientChart B.
Let bar g_i=presentationQuotientMap A_i B_i f_i g_i h_i, and bar g_Π be the same native constructor
on the indexed maps and the earned indexed square. Let x_i∈relationEndPairs(A_i),
y_i∈relationEndPairs(B_i) and suppose g_i∘b_{x_i}=b_{y_i}∘g_i.

Π_i g_i intertwines the original coefficient End maps of Φ(x) and Φ(y).

Source: derived here.
-/
theorem piCoefficient_square (A : ∀ i, P i →ₗ[R] N i)
    (B : ∀ i, Q i →ₗ[R] L i) (g : ∀ i, N i →ₗ[R] L i)
    (x : ∀ i, relationEndPairs (A i)) (y : ∀ i, relationEndPairs (B i))
    (hg : ∀ i, (g i).comp (coefficientEnd (x i)) = (coefficientEnd (y i)).comp (g i)) :
    (LinearMap.piMap g).comp (coefficientEnd (piRelationPair A x)) =
      (coefficientEnd (piRelationPair B y)).comp (LinearMap.piMap g) := by
  apply LinearMap.ext
  intro n
  funext i
  exact LinearMap.congr_fun (hg i) (n i)

end MathlibExt.PiRelationCoefficient
