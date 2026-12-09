/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.WeilSpectrumQuotientKernel
import all
  MathlibExtTest.CategoryTheory.Monoidal.Cartesian.Infinitesimal.WeilSpectrumQuotientKernelTests
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
meta import Mathlib.Tactic.NormNum

/-!
The two quotient maps on relative spectrum presheaves impose `x = 0` and then
`y(y - 1) = 0`. Direct and successive quotients both allow a nonconstant idempotent
value of `y`, whereas the intermediate quotient also allows values `2` and `3`.
-/

noncomputable section

open CategoryTheory WeilSpectrum MonoidalCategory Opposite
open scoped RingObj CommRingObj

namespace WeilSpectrumQuotientKernelTests

attribute [local instance] PointwiseRingTest.typeCommRingObj

private def relation : A := y * (y - 1)
private def J : Ideal A := I ⊔ Ideal.span {relation}
private abbrev First := A ⧸ I
private abbrev Direct := A ⧸ J
private abbrev Jbar : Ideal First := J.map (Ideal.Quotient.mkₐ ℚ I)
private abbrev Nested := First ⧸ Jbar

private abbrev Point (S : Type) [CommRing S] [Algebra ℚ S] := PointHom scalars S Bool

private def polynomialAt (v : Bool ⟶ ℚ) : Point A :=
  letI := PolynomialLocus.scalarAlgebra ℚ scalars Bool
  MvPolynomial.aeval (fun i ↦ if i then v else 0)

private theorem polynomial_x (v : Bool ⟶ ℚ) : polynomialAt v x = 0 := by
  let := PolynomialLocus.scalarAlgebra ℚ scalars Bool
  exact MvPolynomial.aeval_X (fun i : Bool ↦ if i then v else 0) false

private theorem polynomial_y (v : Bool ⟶ ℚ) : polynomialAt v y = v := by
  let := PolynomialLocus.scalarAlgebra ℚ scalars Bool
  exact MvPolynomial.aeval_X (fun i : Bool ↦ if i then v else 0) true

private theorem polynomial_relation (v : Bool ⟶ ℚ) : polynomialAt v relation = v * (v - 1) := by
  let := PolynomialLocus.scalarAlgebra ℚ scalars Bool
  rw [relation, map_mul, map_sub, map_one, polynomial_y]

private theorem killsI (v : Bool ⟶ ℚ) : ∀ a ∈ I, polynomialAt v a = 0 := by
  let := PolynomialLocus.scalarAlgebra ℚ scalars Bool
  have h : I ≤ RingHom.ker (polynomialAt v).toRingHom := by
    apply Ideal.span_le.mpr
    intro a ha
    obtain rfl : a = x := ha
    exact polynomial_x v
  exact fun a ha ↦ h ha

private theorem killsJ (v : Bool ⟶ ℚ) (hv : v * (v - 1) = 0) :
    ∀ a ∈ J, polynomialAt v a = 0 := by
  let := PolynomialLocus.scalarAlgebra ℚ scalars Bool
  have h : J ≤ RingHom.ker (polynomialAt v).toRingHom := by
    apply sup_le
    · exact killsI v
    · apply Ideal.span_le.mpr
      intro a ha
      obtain rfl : a = relation := ha
      exact (polynomial_relation v).trans hv
  exact fun a ha ↦ h ha

private def firstLift (v : Bool ⟶ ℚ) : Point First := by
  let := PolynomialLocus.scalarAlgebra ℚ scalars Bool
  exact Ideal.Quotient.liftₐ I (polynomialAt v) (killsI v)

private theorem first_mk (v : Bool ⟶ ℚ) (a : A) :
    firstLift v (Ideal.Quotient.mkₐ ℚ I a) = polynomialAt v a := by
  let := PolynomialLocus.scalarAlgebra ℚ scalars Bool
  exact AlgHom.congr_fun (Ideal.Quotient.liftₐ_comp I (polynomialAt v) (killsI v)) a

private theorem killsJbar (v : Bool ⟶ ℚ) (hv : v * (v - 1) = 0) :
    ∀ a ∈ Jbar, firstLift v a = 0 := by
  let := PolynomialLocus.scalarAlgebra ℚ scalars Bool
  have h : Jbar ≤ RingHom.ker (firstLift v).toRingHom := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    change firstLift v (Ideal.Quotient.mkₐ ℚ I a) = 0
    rw [first_mk]
    exact killsJ v hv a ha
  exact fun a ha ↦ h ha

private def directValues : Bool ⟶ ℚ := ↾fun b ↦ if b then 1 else 0
private def nestedValues : Bool ⟶ ℚ := ↾fun b ↦ (b.toNat : ℚ)

private def evalAt (b : Bool) : (Bool ⟶ ℚ) →+* ℚ where
  toFun f := f b
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private theorem directValues_relation : directValues * (directValues - 1) = 0 := by
  apply ConcreteCategory.hom_ext
  intro b
  change evalAt b (directValues * (directValues - 1)) = evalAt b 0
  rw [map_mul, map_sub, map_one, map_zero]
  change directValues b * (directValues b - 1) = 0
  cases b
  · change (0 : ℚ) * (0 - 1) = 0
    exact zero_mul _
  · change (1 : ℚ) * (1 - 1) = 0
    rw [sub_self, mul_zero]

private theorem nestedValues_relation : nestedValues * (nestedValues - 1) = 0 := by
  apply ConcreteCategory.hom_ext
  intro b
  change evalAt b (nestedValues * (nestedValues - 1)) = evalAt b 0
  rw [map_mul, map_sub, map_one, map_zero]
  change nestedValues b * (nestedValues b - 1) = 0
  cases b
  · change (0 : ℚ) * (0 - 1) = 0
    exact zero_mul _
  · change (1 : ℚ) * (1 - 1) = 0
    rw [sub_self, mul_zero]

private def directPoint : Point Direct := by
  let := PolynomialLocus.scalarAlgebra ℚ scalars Bool
  exact Ideal.Quotient.liftₐ J (polynomialAt directValues) (killsJ _ directValues_relation)

private def nestedPoint : Point Nested := by
  let := PolynomialLocus.scalarAlgebra ℚ scalars Bool
  exact Ideal.Quotient.liftₐ Jbar (firstLift nestedValues) (killsJbar _ nestedValues_relation)

private theorem direct_mk (a : A) :
    directPoint (Ideal.Quotient.mkₐ ℚ J a) = polynomialAt directValues a := by
  let := PolynomialLocus.scalarAlgebra ℚ scalars Bool
  exact AlgHom.congr_fun (Ideal.Quotient.liftₐ_comp J _ (killsJ _ directValues_relation)) a

private theorem nested_mk (b : First) :
    nestedPoint (Ideal.Quotient.mkₐ ℚ Jbar b) = firstLift nestedValues b := by
  let := PolynomialLocus.scalarAlgebra ℚ scalars Bool
  exact AlgHom.congr_fun (Ideal.Quotient.liftₐ_comp Jbar _ (killsJbar _ nestedValues_relation)) b

private theorem quotient_at {S : Type} [CommRing S] [Algebra ℚ S] (H : Ideal S)
    (p : Point (S ⧸ H)) (a : S) :
    ((quotientPresheafMap scalars H).app (op Bool) p) a = p (Ideal.Quotient.mkₐ ℚ H a) := rfl

private abbrev directRoute : Point A := (quotientPresheafMap scalars J).app (op Bool) directPoint
private abbrev secondRoute (p : Point Nested) : Point First :=
  (quotientPresheafMap scalars Jbar).app (op Bool) p
private abbrev successiveRoute : Point A :=
  (quotientPresheafMap scalars I).app (op Bool) (secondRoute nestedPoint)

private def readXY (p : Point A) : ℚ × ℚ × ℚ × ℚ := (p x false, p x true, p y false, p y true)

private theorem direct_on (a : A) : directRoute a = polynomialAt directValues a :=
  (quotient_at J directPoint a).trans (direct_mk a)

private theorem successive_on (a : A) : successiveRoute a = polynomialAt nestedValues a :=
  (quotient_at I (secondRoute nestedPoint) a).trans
    ((quotient_at Jbar nestedPoint (Ideal.Quotient.mkₐ ℚ I a)).trans
      ((nested_mk (Ideal.Quotient.mkₐ ℚ I a)).trans (first_mk nestedValues a)))

example : readXY directRoute = (0, 0, 0, 1) := by
  unfold readXY
  rw [(direct_on x).trans (polynomial_x _), (direct_on y).trans (polynomial_y _)]
  decide

example : readXY successiveRoute = (0, 0, 0, 1) := by
  unfold readXY
  rw [(successive_on x).trans (polynomial_x _), (successive_on y).trans (polynomial_y _)]
  decide

private abbrev quotientIso : Nested ≃ₐ[ℚ] Direct :=
  DoubleQuot.quotQuotEquivQuotOfLEₐ ℚ (le_sup_left : I ≤ J)

/-- The independently lifted final points agree under the native double quotient isomorphism. -/
example : letI := PolynomialLocus.scalarAlgebra ℚ scalars Bool
    directPoint.comp quotientIso.toAlgHom = nestedPoint := by
  let := PolynomialLocus.scalarAlgebra ℚ scalars Bool
  apply Ideal.Quotient.algHom_ext ℚ
  apply Ideal.Quotient.algHom_ext ℚ
  apply AlgHom.ext
  intro a
  have h := AlgHom.congr_fun
    (DoubleQuot.quotQuotEquivQuotOfLE_comp_quotQuotMkₐ ℚ (le_sup_left : I ≤ J)) a
  change quotientIso (Ideal.Quotient.mkₐ ℚ Jbar (Ideal.Quotient.mkₐ ℚ I a)) =
    Ideal.Quotient.mkₐ ℚ J a at h
  change directPoint (quotientIso (Ideal.Quotient.mkₐ ℚ Jbar (Ideal.Quotient.mkₐ ℚ I a))) =
    nestedPoint (Ideal.Quotient.mkₐ ℚ Jbar (Ideal.Quotient.mkₐ ℚ I a))
  have hvalues : directValues = nestedValues := by
    apply ConcreteCategory.hom_ext
    intro b
    cases b <;> rfl
  rw [h, direct_mk, nested_mk, first_mk, hvalues]

private def intermediateValues : Bool ⟶ ℚ := ↾fun b ↦ if b then 3 else 2
private abbrev middlePoint := firstLift intermediateValues
private abbrev relationInFirst := Ideal.Quotient.mkₐ ℚ I relation

example : (middlePoint (Ideal.Quotient.mkₐ ℚ I y) false,
    middlePoint (Ideal.Quotient.mkₐ ℚ I y) true) = (2, 3) := by
  simp only [middlePoint, first_mk, polynomial_y]
  decide

private theorem middle_relation : (middlePoint relationInFirst false,
    middlePoint relationInFirst true) = (2, 6) := by
  simp only [middlePoint, relationInFirst, first_mk, polynomial_relation]
  change (evalAt false (intermediateValues * (intermediateValues - 1)),
    evalAt true (intermediateValues * (intermediateValues - 1))) = (2, 6)
  simp only [map_mul, map_sub, map_one]
  change ((2 : ℚ) * (2 - 1), (3 : ℚ) * (3 - 1)) = (2, 6)
  norm_num

private theorem relationInFirst_mem : relationInFirst ∈ Jbar :=
  Ideal.mem_map_of_mem _ ((le_sup_right : Ideal.span {relation} ≤ J)
    (Ideal.subset_span (Set.mem_singleton relation)))

example : ¬ ∃ p : Point Nested, secondRoute p = middlePoint := by
  rintro ⟨p, hp⟩
  let := PolynomialLocus.scalarAlgebra ℚ scalars Bool
  have h := congrArg (fun q : Point First ↦ q relationInFirst false) hp
  change ((quotientPresheafMap scalars Jbar).app (op Bool) p) relationInFirst false =
    middlePoint relationInFirst false at h
  have hzero : Ideal.Quotient.mkₐ ℚ Jbar relationInFirst = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr relationInFirst_mem
  rw [quotient_at, hzero, map_zero] at h
  change (0 : ℚ) = middlePoint relationInFirst false at h
  exact (by decide : (0 : ℚ) ≠ 2) (h.trans (congrArg Prod.fst middle_relation))

end WeilSpectrumQuotientKernelTests
