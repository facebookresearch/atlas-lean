/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.TensorProduct.FinitePiRelationTensorNaturality
public import MathlibExt.LinearAlgebra.Quotient.ProductRelationKernelNaturality
public import MathlibExt.LinearAlgebra.TensorProduct.ProductRelationTensorKernelNaturality

/-!
# Original indexed quotient and finite tensor kernel naturality

The generic kernel readers from the reviewed binary-product cohort are reused as canonical actual presentation-kernel maps. Original indexed quotient and finite tensor charts retain those maps without a desired comparison-isomorphism premise.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open scoped TensorProduct

universe uR uI vM vP vQ vN vL

namespace MathlibExt.PiRelationCoefficient

open FiniteRelationCoefficient ProductRelationCoefficient

variable {R : Type uR} [CommRing R] {I : Type uI} [Finite I]
variable {M : Type vM} [AddCommGroup M] [Module R M]
variable {P : I → Type vP} [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
variable {Q : I → Type vQ} [∀ i, AddCommGroup (Q i)] [∀ i, Module R (Q i)]
variable {N : I → Type vN} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
variable {L : I → Type vL} [∀ i, AddCommGroup (L i)] [∀ i, Module R (L i)]

/-- **Original indexed quotient-kernel charts retain actual presentation maps.**

Let R be commutative, I an index type, A_i:P_i→_R N_i, B_i:Q_i→_R L_i, f_i:P_i→_R Q_i and g_i:N_i→_R
L_i, with h_i:g_i∘A_i=B_i∘f_i. Put c_A=piRelationQuotientChart A and c_B=piRelationQuotientChart B.
Let bar g_i=presentationQuotientMap A_i B_i f_i g_i h_i, and bar g_Π be the same native constructor
on the indexed maps and the earned indexed square. Assume I finite and fix an R-module M. Let
Q_{M,A_i}=(M⊗_R N_i)/range(1_M⊗(range A_i).subtype), with analogous B and indexed quotients. Let T_g
be the actual tensorPresentationMap on these original quotients, and c_{M,A},c_{M,B} the
finitePiTensorQuotientChart maps. For kernel maps let x_i∈relationEndPairs(A_i),
y_i∈relationEndPairs(B_i) and hg_i:g_i∘coefficientEnd(x_i)=coefficientEnd(y_i)∘g_i. Let K_{g_i} be
the actual presentationCoefficientKernelMap, with K_{g,Π} its indexed version. Let κ_A,κ_B be the
original indexed kernel charts; tensor kernel symbols use their actual
tensorPresentationCoefficientKernelMap and finitePiTensorKernelChart analogues.

κ_B∘K_{g,Π}=(Π_i K_{g_i})∘κ_A on the original coupled quotient kernels.

Source: derived here.
-/
theorem piRelationKernelChart_naturality (A : ∀ i, P i →ₗ[R] N i)
    (B : ∀ i, Q i →ₗ[R] L i) (f : ∀ i, P i →ₗ[R] Q i)
    (g : ∀ i, N i →ₗ[R] L i) (h : ∀ i, (g i).comp (A i) = (B i).comp (f i))
    (x : ∀ i, relationEndPairs (A i)) (y : ∀ i, relationEndPairs (B i))
    (hg : ∀ i, (g i).comp (coefficientEnd (x i)) = (coefficientEnd (y i)).comp (g i)) :
    (piRelationKernelChart B y).toLinearMap.comp
      (presentationCoefficientKernelMap (LinearMap.piMap A) (LinearMap.piMap B)
        (LinearMap.piMap f) (LinearMap.piMap g) (piPresentation_square A B f g h)
        (piRelationPair A x) (piRelationPair B y) (piCoefficient_square A B g x y hg)) =
    (LinearMap.piMap (fun i =>
      presentationCoefficientKernelMap (A i) (B i) (f i) (g i) (h i) (x i) (y i) (hg i))).comp
      (piRelationKernelChart A x).toLinearMap := by
  apply LinearMap.ext
  intro q
  funext i
  apply Subtype.ext
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    piRelationKernelChart_apply, presentationCoefficientKernelMap_value] using
    congrFun (LinearMap.congr_fun (piRelationQuotientChart_naturality A B f g h) q) i

/-- **Finite indexed tensor-kernel charts retain actual presentation maps.**

Let R be commutative, I an index type, A_i:P_i→_R N_i, B_i:Q_i→_R L_i, f_i:P_i→_R Q_i and g_i:N_i→_R
L_i, with h_i:g_i∘A_i=B_i∘f_i. Put c_A=piRelationQuotientChart A and c_B=piRelationQuotientChart B.
Let bar g_i=presentationQuotientMap A_i B_i f_i g_i h_i, and bar g_Π be the same native constructor
on the indexed maps and the earned indexed square. Assume I finite and fix an R-module M. Let
Q_{M,A_i}=(M⊗_R N_i)/range(1_M⊗(range A_i).subtype), with analogous B and indexed quotients. Let T_g
be the actual tensorPresentationMap on these original quotients, and c_{M,A},c_{M,B} the
finitePiTensorQuotientChart maps. For kernel maps let x_i∈relationEndPairs(A_i),
y_i∈relationEndPairs(B_i) and hg_i:g_i∘coefficientEnd(x_i)=coefficientEnd(y_i)∘g_i. Let K_{g_i} be
the actual presentationCoefficientKernelMap, with K_{g,Π} its indexed version. Let κ_A,κ_B be the
original indexed kernel charts; tensor kernel symbols use their actual
tensorPresentationCoefficientKernelMap and finitePiTensorKernelChart analogues.

κ_{M,B}∘K_{M,g,Π}=(Π_i K_{M,g_i})∘κ_{M,A}. The tensor quotients and kernel subtypes are the original
ones, and I is finite.

Source: derived here.
-/
theorem finitePiTensorKernelChart_naturality (A : ∀ i, P i →ₗ[R] N i)
    (B : ∀ i, Q i →ₗ[R] L i) (f : ∀ i, P i →ₗ[R] Q i)
    (g : ∀ i, N i →ₗ[R] L i) (h : ∀ i, (g i).comp (A i) = (B i).comp (f i))
    (x : ∀ i, relationEndPairs (A i)) (y : ∀ i, relationEndPairs (B i))
    (hg : ∀ i, (g i).comp (coefficientEnd (x i)) = (coefficientEnd (y i)).comp (g i)) :
    (finitePiTensorKernelChart (M := M) B y).toLinearMap.comp
      (tensorPresentationCoefficientKernelMap (M := M)
        (LinearMap.piMap A) (LinearMap.piMap B) (LinearMap.piMap f) (LinearMap.piMap g)
        (piPresentation_square A B f g h) (piRelationPair A x) (piRelationPair B y)
        (piCoefficient_square A B g x y hg)) =
    (LinearMap.piMap (fun i => tensorPresentationCoefficientKernelMap (M := M)
      (A i) (B i) (f i) (g i) (h i) (x i) (y i) (hg i))).comp
        (finitePiTensorKernelChart (M := M) A x).toLinearMap := by
  apply LinearMap.ext
  intro q
  funext i
  apply Subtype.ext
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    finitePiTensorKernelChart_apply]
  change finitePiTensorQuotientChart M B
      (tensorPresentationMap M (LinearMap.piMap A) (LinearMap.piMap B)
        (LinearMap.piMap f) (LinearMap.piMap g) (piPresentation_square A B f g h) q) i =
    tensorPresentationMap M (A i) (B i) (f i) (g i) (h i)
      (finitePiTensorQuotientChart M A q i)
  exact congrFun (LinearMap.congr_fun
    (finitePiTensorQuotientChart_naturality (M := M) A B f g h) q) i

end MathlibExt.PiRelationCoefficient
