/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Quotient.PiRelationCoefficientCokernel
public import MathlibExt.LinearAlgebra.Quotient.PiRelationPresentationNaturality

/-!
# Actual coefficient-action cokernel maps and indexed naturality

The original presentation and coefficient squares preserve the actual operator
range. Native mapQ therefore gives the cokernel map, and the earned original Pi
cokernel chart retains the induced maps on every original component class.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uI vP vQ vN vL

namespace MathlibExt.PiRelationRange

open FiniteRelationCoefficient PiRelationCoefficient

variable {R : Type uR} [CommRing R] {I : Type uI}
variable {P : I → Type vP} [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
variable {Q : I → Type vQ} [∀ i, AddCommGroup (Q i)] [∀ i, Module R (Q i)]
variable {N : I → Type vN} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
variable {L : I → Type vL} [∀ i, AddCommGroup (L i)] [∀ i, Module R (L i)]

/-- **An actual operator square preserves its original image submodule.**
For \(R\)-modules \(U,V\), \(b\in\operatorname{End}_R U\),
\(c\in\operatorname{End}_R V\), and \(g:U\to_R V\) with \(gb=cg\),
one has \(\operatorname{range} b\le g^{-1}(\operatorname{range} c)\).
This local proof supplies the native quotient map, not a new comparison factory.

Source: derived here.
-/
private theorem operatorRange_preserved {U V : Type*} [AddCommGroup U] [AddCommGroup V]
    [Module R U] [Module R V] (b : Module.End R U) (c : Module.End R V)
    (g : U →ₗ[R] V) (h : g.comp b = c.comp g) :
    LinearMap.range b ≤ (LinearMap.range c).comap g := by
  rintro q ⟨z, rfl⟩
  exact ⟨g z, (LinearMap.congr_fun h z).symm⟩

/-- **Actual indexed presentation map on coefficient-action cokernels.**
Let \(A_i:P_i\to_R N_i\), \(B_i:Q_i\to_R L_i\), \(g_i A_i=B_i f_i\),
and paired actions \(x_i,y_i\) satisfy \(g_i b_{x_i}=b_{y_i}g_i\).
Put \(\bar g_\Pi\) equal to the original presentationQuotientMap, with its
earned actual coefficient square. The native quotient map sends
\(C_{A,\Pi}/\operatorname{range} b_{A,\Pi}\) to
\(C_{B,\Pi}/\operatorname{range} b_{B,\Pi}\) and retains \([q]\mapsto[\bar g_\Pi(q)]\).

Source: derived here.
-/
def piRelationCoefficientCokernelMap (A : ∀ i, P i →ₗ[R] N i)
    (B : ∀ i, Q i →ₗ[R] L i) (f : ∀ i, P i →ₗ[R] Q i) (g : ∀ i, N i →ₗ[R] L i)
    (h : ∀ i, (g i).comp (A i) = (B i).comp (f i))
    (x : ∀ i, relationEndPairs (A i)) (y : ∀ i, relationEndPairs (B i))
    (hg : ∀ i, (g i).comp (coefficientEnd (x i)) = (coefficientEnd (y i)).comp (g i)) :
    (((∀ i, N i) ⧸ LinearMap.range (LinearMap.piMap A)) ⧸
      LinearMap.range (relationQuotientEnd (piRelationPair A x))) →ₗ[R]
    (((∀ i, L i) ⧸ LinearMap.range (LinearMap.piMap B)) ⧸
      LinearMap.range (relationQuotientEnd (piRelationPair B y))) :=
  let u := presentationQuotientMap (LinearMap.piMap A) (LinearMap.piMap B)
    (LinearMap.piMap f) (LinearMap.piMap g) (piPresentation_square A B f g h)
  (LinearMap.range (relationQuotientEnd (piRelationPair A x))).mapQ
    (LinearMap.range (relationQuotientEnd (piRelationPair B y))) u
    (operatorRange_preserved _ _ u
      (presentationQuotientMap_action (LinearMap.piMap A) (LinearMap.piMap B)
        (LinearMap.piMap f) (LinearMap.piMap g) (piPresentation_square A B f g h)
        (piRelationPair A x) (piRelationPair B y) (piCoefficient_square A B g x y hg)))

/-- **Original indexed cokernel map retains its actual quotient representative.**
For the same original maps and paired actions, and \(q\in C_{A,\Pi}\),
\(\operatorname{piRelationCoefficientCokernelMap}([q])=[\bar g_\Pi(q)]\),
where the target quotient is by the actual \(\operatorname{range} b_{B,\Pi}\).

Source: derived here.
-/
@[simp]
theorem piRelationCoefficientCokernelMap_mk (A : ∀ i, P i →ₗ[R] N i)
    (B : ∀ i, Q i →ₗ[R] L i) (f : ∀ i, P i →ₗ[R] Q i) (g : ∀ i, N i →ₗ[R] L i)
    (h : ∀ i, (g i).comp (A i) = (B i).comp (f i))
    (x : ∀ i, relationEndPairs (A i)) (y : ∀ i, relationEndPairs (B i))
    (hg : ∀ i, (g i).comp (coefficientEnd (x i)) = (coefficientEnd (y i)).comp (g i))
    (q : (∀ i, N i) ⧸ LinearMap.range (LinearMap.piMap A)) :
    piRelationCoefficientCokernelMap A B f g h x y hg (Submodule.Quotient.mk q) =
      Submodule.Quotient.mk (presentationQuotientMap (LinearMap.piMap A)
        (LinearMap.piMap B) (LinearMap.piMap f) (LinearMap.piMap g)
        (piPresentation_square A B f g h) q) := rfl

/-- **Earned indexed operator-cokernel charts retain the original presentation square.**
For \(A_i,B_i,f_i,g_i,h_i,x_i,y_i,hg_i\) above, \(q\in C_{A,\Pi}\) and \(i\in I\),
the target component of the actual cokernel map is
\([\bar g_i(c_A(q)_i)]\), where \(\bar g_i\) is the original component
presentationQuotientMap and the bracket is modulo \(\operatorname{range}b_{y_i}\).

Source: derived here.
-/
theorem piRelationCoefficientCokernelChart_naturality_mk
    (A : ∀ i, P i →ₗ[R] N i) (B : ∀ i, Q i →ₗ[R] L i)
    (f : ∀ i, P i →ₗ[R] Q i) (g : ∀ i, N i →ₗ[R] L i)
    (h : ∀ i, (g i).comp (A i) = (B i).comp (f i))
    (x : ∀ i, relationEndPairs (A i)) (y : ∀ i, relationEndPairs (B i))
    (hg : ∀ i, (g i).comp (coefficientEnd (x i)) = (coefficientEnd (y i)).comp (g i))
    (q : (∀ i, N i) ⧸ LinearMap.range (LinearMap.piMap A)) (i : I) :
    piRelationCoefficientCokernelChart B y
      (piRelationCoefficientCokernelMap A B f g h x y hg (Submodule.Quotient.mk q)) i =
    Submodule.Quotient.mk (presentationQuotientMap (A i) (B i) (f i) (g i) (h i)
      (piRelationQuotientChart A q i)) := by
  simp only [piRelationCoefficientCokernelMap_mk, piRelationCoefficientCokernelChart_mk]
  apply congrArg Submodule.Quotient.mk
  exact congrFun (LinearMap.congr_fun (piRelationQuotientChart_naturality A B f g h) q) i

end MathlibExt.PiRelationRange
