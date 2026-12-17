/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.HomotopyCoefficientClassAction
public import Mathlib.Algebra.Ring.Subring.Basic

/-!
# Centralizer-linear operators on original Hom-complex homology

For preadditive \(C\), cochain complexes \(K,L\), and \(n\in\mathbb Z\), let
\(Q\) be the native homotopy quotient and let \(a\in\operatorname{End}(Q(L[n]))\).
The centralizer \(A=C(a)\) acts on the original degree-\(n\) class group by
native postcomposition. The operator \(\xi\mapsto a\xi\) is \(A\)-linear,
because every coefficient commutes with \(a\).

When \(a^2=a\), its image is its fixed subgroup and its kernel is the image
of \(1-a\). The same operator is transported to the existing native homology
of the original Hom complex. No homology-vanishing or scalar-invertibility
condition is needed.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory

namespace CochainComplex.HomComplex

universe uC vC

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  (K L : CochainComplex C ℤ) (n : ℤ)
  (a : End ((HomotopyCategory.quotient C (.up ℤ)).obj (L⟦n⟧)))

/-- **An actual homotopy endomorphism is linear over its centralizer.**
Let \(a\in\operatorname{End}(Q(L[n]))\) and \(A=C(a)\). On the original
degree-\(n\) Hom-complex classes, the map \(\xi\mapsto a\xi\) is \(A\)-linear
for the coefficient action induced by the centralizer inclusion.

Source: derived here.
-/
def centralizerHomotopyOperator :
    letI := moduleOfHomotopyCoefficients K L n
      (Subring.centralizer ({a} : Set (End _))).subtype
    CohomologyClass K L n →ₗ[Subring.centralizer ({a} : Set (End _))]
      CohomologyClass K L n := by
  letI := moduleOfHomotopyCoefficients K L n (RingHom.id (End _))
  letI := moduleOfHomotopyCoefficients K L n
    (Subring.centralizer ({a} : Set (End _))).subtype
  refine { toFun := fun x => a • x, map_add' := smul_add a, map_smul' := ?_ }
  intro b x
  change a • ((b : End _) • x) = (b : End _) • (a • x)
  rw [← mul_smul, ← mul_smul]
  have h : a * (b : End _) = (b : End _) * a :=
    (Subring.mem_centralizer_iff.mp b.property) a (by simp)
  exact congrArg (fun t : End _ => t • x) h

/-- **The centralizer operator has its original coefficient formula.**
For \(a\in\operatorname{End}(Q(L[n]))\), the centralizer-linear operator
sends \(\xi\) to the native endomorphism action \(a\xi\). The ambient End
action and restricted centralizer action are the transported native actions.

Source: derived here.
-/
theorem centralizerHomotopyOperator_apply (x : CohomologyClass K L n) :
    letI := moduleOfHomotopyCoefficients K L n (RingHom.id (End _))
    letI := moduleOfHomotopyCoefficients K L n
      (Subring.centralizer ({a} : Set (End _))).subtype
    centralizerHomotopyOperator K L n a x = a • x := rfl

/-- **The kernel is the actual class annihilator.**
For the centralizer of \(a\in\operatorname{End}(Q(L[n]))\), a degree-\(n\)
class belongs to the native linear kernel exactly when \(a\xi=0\).

Source: derived here.
-/
theorem mem_centralizerHomotopyOperator_ker (x : CohomologyClass K L n) :
    letI := moduleOfHomotopyCoefficients K L n (RingHom.id (End _))
    letI := moduleOfHomotopyCoefficients K L n
      (Subring.centralizer ({a} : Set (End _))).subtype
    x ∈ (centralizerHomotopyOperator K L n a).ker ↔ a • x = 0 := Iff.rfl

/-- **An idempotent homotopy endomorphism gives an idempotent class operator.**
If \(a^2=a\) in \(\operatorname{End}(Q(L[n]))\), then the centralizer-linear
operator on the original class group satisfies \(P\circ P=P\).

Source: derived here.
-/
theorem centralizerHomotopyOperator_idempotent (ha : a * a = a) :
    letI := moduleOfHomotopyCoefficients K L n
      (Subring.centralizer ({a} : Set (End _))).subtype
    (centralizerHomotopyOperator K L n a).comp (centralizerHomotopyOperator K L n a) =
      centralizerHomotopyOperator K L n a := by
  letI := moduleOfHomotopyCoefficients K L n (RingHom.id (End _))
  letI := moduleOfHomotopyCoefficients K L n
    (Subring.centralizer ({a} : Set (End _))).subtype
  ext x
  change a • (a • x) = a • x
  rw [← mul_smul, ha]

/-- **The image of an idempotent is exactly its fixed classes.**
If \(a^2=a\) in \(\operatorname{End}(Q(L[n]))\), a degree-\(n\) class is in
the image of \(P\xi=a\xi\) exactly when \(P\xi=\xi\).

Source: derived here.
-/
theorem mem_centralizerHomotopyOperator_range_iff (ha : a * a = a)
    (x : CohomologyClass K L n) :
    letI := moduleOfHomotopyCoefficients K L n
      (Subring.centralizer ({a} : Set (End _))).subtype
    x ∈ (centralizerHomotopyOperator K L n a).range ↔
      centralizerHomotopyOperator K L n a x = x := by
  letI := moduleOfHomotopyCoefficients K L n (RingHom.id (End _))
  letI := moduleOfHomotopyCoefficients K L n
    (Subring.centralizer ({a} : Set (End _))).subtype
  constructor
  · rintro ⟨y, rfl⟩
    change a • (a • y) = a • y
    rw [← mul_smul, ha]
  · intro h
    exact ⟨x, h⟩

/-- **The complementary image is the idempotent's kernel.**
If \(a^2=a\), the original centralizer-linear class operator \(P\xi=a\xi\)
satisfies \(\ker P=\operatorname{im}(1-P)\), as actual native submodules.

Source: derived here.
-/
theorem centralizerHomotopyOperator_ker_eq_complement_range (ha : a * a = a) :
    letI := moduleOfHomotopyCoefficients K L n
      (Subring.centralizer ({a} : Set (End _))).subtype
    (centralizerHomotopyOperator K L n a).ker =
      (LinearMap.id - centralizerHomotopyOperator K L n a).range := by
  letI := moduleOfHomotopyCoefficients K L n (RingHom.id (End _))
  letI := moduleOfHomotopyCoefficients K L n
    (Subring.centralizer ({a} : Set (End _))).subtype
  ext x
  constructor
  · intro hx
    refine ⟨x, ?_⟩
    simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.mem_ker.mp hx, sub_zero]
  · rintro ⟨y, rfl⟩
    change a • (y - a • y) = 0
    rw [smul_sub, ← mul_smul, ha, sub_self]

/-- **The original class has its projected and complementary decomposition.**
For the centralizer-linear operator \(P\xi=a\xi\) on degree-\(n\) classes,
\(\xi=P\xi+(1-P)\xi\). If \(a\) is idempotent, the first term is fixed and
the second lies in the kernel by the preceding native criteria.

Source: derived here.
-/
theorem centralizerHomotopyOperator_decomposition (x : CohomologyClass K L n) :
    letI := moduleOfHomotopyCoefficients K L n
      (Subring.centralizer ({a} : Set (End _))).subtype
    x = centralizerHomotopyOperator K L n a x +
      (LinearMap.id - centralizerHomotopyOperator K L n a) x := by
  letI := moduleOfHomotopyCoefficients K L n
    (Subring.centralizer ({a} : Set (End _))).subtype
  simp only [LinearMap.sub_apply, LinearMap.id_apply]
  exact (sub_add_cancel x (centralizerHomotopyOperator K L n a x)).symm.trans
    (add_comm _ _)

/-- **The same centralizer operator acts on native Hom-complex homology.**
For \(A=C(a)\subseteq\operatorname{End}(Q(L[n]))\), transport the actual
class operator through the native homology-to-class additive chart. This is
an \(A\)-linear endomorphism of the original Hom-complex homology object.

Source: derived here.
-/
def centralizerHomologyOperator :
    letI := moduleOfHomotopyCoefficients K L n
      (Subring.centralizer ({a} : Set (End _))).subtype
    letI := homologyModuleOfHomotopyCoefficients K L n
      (Subring.centralizer ({a} : Set (End _))).subtype
    (HomComplex K L).homology n →ₗ[Subring.centralizer ({a} : Set (End _))]
      (HomComplex K L).homology n := by
  letI := moduleOfHomotopyCoefficients K L n
    (Subring.centralizer ({a} : Set (End _))).subtype
  letI := homologyModuleOfHomotopyCoefficients K L n
    (Subring.centralizer ({a} : Set (End _))).subtype
  let e := (homologyAddEquiv K L n).linearEquiv
    (Subring.centralizer ({a} : Set (End _)))
  exact e.symm.toLinearMap.comp ((centralizerHomotopyOperator K L n a).comp e.toLinearMap)

/-- **The actual homology and class operators have the same chart.**
For \(a\in\operatorname{End}(Q(L[n]))\), the native homology chart sends
\(P_H\eta\) to \(P\operatorname{homologyChart}(\eta)\), with the original
homology and class objects and their centralizer coefficient modules.

Source: derived here.
-/
theorem centralizerHomologyOperator_chart (x : (HomComplex K L).homology n) :
    letI := moduleOfHomotopyCoefficients K L n
      (Subring.centralizer ({a} : Set (End _))).subtype
    letI := homologyModuleOfHomotopyCoefficients K L n
      (Subring.centralizer ({a} : Set (End _))).subtype
    homologyAddEquiv K L n (centralizerHomologyOperator K L n a x) =
      centralizerHomotopyOperator K L n a (homologyAddEquiv K L n x) := by
  letI := moduleOfHomotopyCoefficients K L n
    (Subring.centralizer ({a} : Set (End _))).subtype
  letI := homologyModuleOfHomotopyCoefficients K L n
    (Subring.centralizer ({a} : Set (End _))).subtype
  change homologyAddEquiv K L n ((homologyAddEquiv K L n).symm
      (centralizerHomotopyOperator K L n a (homologyAddEquiv K L n x))) = _
  exact (homologyAddEquiv K L n).apply_symm_apply _

end CochainComplex.HomComplex
