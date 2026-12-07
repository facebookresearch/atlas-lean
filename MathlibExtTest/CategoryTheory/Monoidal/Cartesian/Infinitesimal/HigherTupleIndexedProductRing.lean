/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleIndexedProductRing
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
# Order-two tuples of three residue rings

The three factor tuples have zero cubic words but retain quadratic words. The forward
comparison and the inverse are evaluated on separately constructed tuples. A repeated
label selection changes the second coordinate without changing the first.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory
open scoped CommRingObj RingObj

namespace HigherTupleIndexedProductRingTest

open higherInfinitesimalsTuple (coord indexedProductRingIso indexedProductRingIso_hom_π
  indexedProductRingIso_inv_coord_proj select select_coord)

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev A : Fin 3 → Type := ![ZMod 8, ZMod 27, ZMod 64]
private instance (a : Fin 3) : CommRing (A a) := by
  refine Fin.cases (motive := fun j ↦ CommRing (A j)) ?_ (fun j ↦ ?_) a
  · exact inferInstanceAs (CommRing (ZMod 8))
  · refine Fin.cases (motive := fun j ↦ CommRing (A j.succ)) ?_ (fun j ↦ ?_) j
    · exact inferInstanceAs (CommRing (ZMod 27))
    · refine Fin.cases (motive := fun j ↦ CommRing (A j.succ.succ)) ?_ (fun j ↦ j.elim0) j
      exact inferInstanceAs (CommRing (ZMod 64))

private abbrev L (B : Type) [CommRing B] := higherInfinitesimalsTuple B 2 2
private abbrev T := 𝟙_ Type
private abbrev P := ∀ a, A a
private abbrev factor (a : Fin 3) := CommRingObjCat.mk (A a)
private abbrev productRing := CommRingObjCat.mk P
private abbrev locus (a : Fin 3) := L (A a)

private abbrev projection (a : Fin 3) : P ⟶ A a := ↾fun x ↦ x a
private instance (a : Fin 3) : IsRingHom (projection a) where
  zero_hom := rfl
  one_hom := rfl
  add_hom := rfl
  mul_hom := rfl

private def proj (a : Fin 3) : productRing ⟶ factor a := ⟨projection a⟩
private abbrev carrierProduct : IsLimit (Fan.mk P fun a ↦ (proj a).hom) :=
  (Types.productLimitCone A).isLimit
private abbrev comparison : L P ≅ ∏ᶜ locus := indexedProductRingIso 2 2 proj carrierProduct

private def value (a : Fin 3) (i : Fin 2) : A a := by
  refine Fin.cases (motive := fun j ↦ A j) ?_ (fun j ↦ ?_) a
  · exact if i = 0 then 2 else 6
  · refine Fin.cases (motive := fun j ↦ A j.succ) ?_ (fun j ↦ ?_) j
    · exact if i = 0 then 0 else 3
    · refine Fin.cases (motive := fun j ↦ A j.succ.succ) ?_ (fun j ↦ j.elim0) j
      exact if i = 0 then 4 else 8

private theorem value_cubic (a : Fin 3) (i j l : Fin 2) :
    value a i * value a j * value a l = 0 := by
  fin_cases a
  · have all : ∀ i j l : Fin 2, ((if i = 0 then 2 else 6) : ZMod 8) *
        (if j = 0 then 2 else 6) * (if l = 0 then 2 else 6) = 0 := by decide
    exact all i j l
  · have all : ∀ i j l : Fin 2, ((if i = 0 then 0 else 3) : ZMod 27) *
        (if j = 0 then 0 else 3) * (if l = 0 then 0 else 3) = 0 := by decide
    exact all i j l
  · have all : ∀ i j l : Fin 2, ((if i = 0 then 4 else 8) : ZMod 64) *
        (if j = 0 then 4 else 8) * (if l = 0 then 4 else 8) = 0 := by decide
    exact all i j l

private def entry (a : Fin 3) (i : Fin 2) : T ⟶ A a := ↾fun _ ↦ value a i
private def productEntry (i : Fin 2) : T ⟶ P := ↾fun _ a ↦ value a i

private theorem factorWords (a : Fin 3) (word : Fin 3 → Fin 2) :
    (∏ j, entry a (word j)) = 0 := by
  apply ConcreteCategory.hom_ext
  intro _
  rw [Fin.prod_univ_three]
  exact value_cubic a (word 0) (word 1) (word 2)

private theorem productWords (word : Fin 3 → Fin 2) :
    (∏ j, productEntry (word j)) = 0 := by
  apply ConcreteCategory.hom_ext
  intro _
  rw [Fin.prod_univ_three]
  funext a
  exact value_cubic a (word 0) (word 1) (word 2)

private def productPoint : T ⟶ L P :=
  higherInfinitesimalsTuple.lift P 2 2 productEntry productWords
private def factorPoint (a : Fin 3) : T ⟶ locus a :=
  higherInfinitesimalsTuple.lift (A a) 2 2 (entry a) (factorWords a)
private def familyPoint : T ⟶ ∏ᶜ locus := Pi.lift factorPoint
private def recoveredPoint : T ⟶ L P := familyPoint ≫ comparison.inv

private theorem forward_read (a : Fin 3) (i : Fin 2) :
    (productPoint ≫ comparison.hom ≫ Pi.π locus a ≫ coord (A a) 2 2 i) PUnit.unit =
      value a i := by
  rw [higherInfinitesimalsTuple.indexedProductRingIso_hom_π_assoc,
    higherInfinitesimalsTuple.map_coord, productPoint,
    higherInfinitesimalsTuple.lift_coord_assoc]
  rfl

private theorem inverse_read (a : Fin 3) (i : Fin 2) :
    (recoveredPoint ≫ coord P 2 2 i) PUnit.unit a = value a i := by
  change (recoveredPoint ≫ coord P 2 2 i ≫ (proj a).hom) PUnit.unit = _
  rw [recoveredPoint, Category.assoc, indexedProductRingIso_inv_coord_proj,
    familyPoint, Pi.lift_comp_π_assoc, factorPoint, higherInfinitesimalsTuple.lift_coord]
  rfl

example :
    (productPoint ≫ comparison.hom ≫ Pi.π locus 0 ≫ coord (A 0) 2 2 1) PUnit.unit = 6 ∧
    (productPoint ≫ comparison.hom ≫ Pi.π locus 1 ≫ coord (A 1) 2 2 1) PUnit.unit = 3 ∧
    (productPoint ≫ comparison.hom ≫ Pi.π locus 2 ≫ coord (A 2) 2 2 1) PUnit.unit = 8 :=
  ⟨forward_read 0 1, forward_read 1 1, forward_read 2 1⟩

example : (recoveredPoint ≫ coord P 2 2 0) PUnit.unit 0 = 2 ∧
    (recoveredPoint ≫ coord P 2 2 1) PUnit.unit 1 = 3 ∧
    (recoveredPoint ≫ coord P 2 2 0) PUnit.unit 2 = 4 :=
  ⟨inverse_read 0 0, inverse_read 1 1, inverse_read 2 0⟩

example : (recoveredPoint ≫ coord P 2 2 0) PUnit.unit 0 *
    (recoveredPoint ≫ coord P 2 2 1) PUnit.unit 0 = 4 := by
  rw [inverse_read, inverse_read]
  exact (by decide : (2 : ZMod 8) * 6 = 4)

example : ((recoveredPoint ≫ coord P 2 2 0) PUnit.unit 2) ^ 2 ≠ 0 := by
  rw [inverse_read]
  exact (by decide : (4 : ZMod 64) ^ 2 ≠ 0)

example (a : Fin 3) (i : Fin 2) :
    (productPoint ≫ comparison.hom ≫ Pi.π locus a ≫ coord (A a) 2 2 i) PUnit.unit =
      value a i := by
  unfold comparison indexedProductRingIso
  change (productPoint ≫ Pi.lift (fun a ↦ higherInfinitesimalsTuple.map 2 2 (proj a)) ≫
    Pi.π locus a ≫ coord (A a) 2 2 i) PUnit.unit = _
  rw [Pi.lift_comp_π_assoc, higherInfinitesimalsTuple.map_coord,
    productPoint, higherInfinitesimalsTuple.lift_coord_assoc]
  rfl

example (a : Fin 3) (i : Fin 2) :
    (familyPoint ≫ comparison.inv ≫ coord P 2 2 i) PUnit.unit a = value a i := by
  change (familyPoint ≫ comparison.inv ≫ coord P 2 2 i ≫ (proj a).hom) PUnit.unit = _
  unfold comparison indexedProductRingIso
  simp only [higherInfinitesimalsTuple.lift_coord_assoc]
  change (familyPoint ≫ Fan.IsLimit.lift carrierProduct
    (fun j ↦ Pi.π locus j ≫ coord (A j) 2 2 i) ≫
      (Fan.mk P (fun b ↦ (proj b).hom)).proj a) PUnit.unit = _
  rw [Fan.IsLimit.fac, familyPoint, Pi.lift_comp_π_assoc, factorPoint,
    higherInfinitesimalsTuple.lift_coord]
  rfl

example : (familyPoint ≫ comparison.inv ≫ coord P 2 2 0) PUnit.unit 0 *
    (familyPoint ≫ comparison.inv ≫ coord P 2 2 1) PUnit.unit 0 = 4 := by
  change (familyPoint ≫ comparison.inv ≫ coord P 2 2 0 ≫ (proj 0).hom) PUnit.unit *
    (familyPoint ≫ comparison.inv ≫ coord P 2 2 1 ≫ (proj 0).hom) PUnit.unit = _
  unfold comparison indexedProductRingIso
  simp only [higherInfinitesimalsTuple.lift_coord_assoc]
  change (familyPoint ≫ Fan.IsLimit.lift carrierProduct
    (fun j ↦ Pi.π locus j ≫ coord (A j) 2 2 0) ≫
      (Fan.mk P (fun b ↦ (proj b).hom)).proj 0) PUnit.unit *
    (familyPoint ≫ Fan.IsLimit.lift carrierProduct
      (fun j ↦ Pi.π locus j ≫ coord (A j) 2 2 1) ≫
        (Fan.mk P (fun b ↦ (proj b).hom)).proj 0) PUnit.unit = _
  simp only [Fan.IsLimit.fac, familyPoint, Pi.lift_comp_π_assoc, factorPoint,
    higherInfinitesimalsTuple.lift_coord]
  exact (by decide : (2 : ZMod 8) * 6 = 4)

example : ((familyPoint ≫ comparison.inv ≫ coord P 2 2 0) PUnit.unit 2) ^ 2 = 16 := by
  change ((familyPoint ≫ comparison.inv ≫ coord P 2 2 0 ≫ (proj 2).hom) PUnit.unit) ^ 2 = _
  unfold comparison indexedProductRingIso
  simp only [higherInfinitesimalsTuple.lift_coord_assoc]
  change ((familyPoint ≫ Fan.IsLimit.lift carrierProduct
    (fun j ↦ Pi.π locus j ≫ coord (A j) 2 2 0) ≫
      (Fan.mk P (fun b ↦ (proj b).hom)).proj 2) PUnit.unit) ^ 2 = _
  rw [Fan.IsLimit.fac, familyPoint, Pi.lift_comp_π_assoc, factorPoint,
    higherInfinitesimalsTuple.lift_coord]
  exact (by decide : (4 : ZMod 64) ^ 2 = 16)

private abbrev repeatFirst : Fin 2 → Fin 2 := fun _ ↦ 0

example : (productPoint ≫ select P 2 repeatFirst ≫ coord P 2 2 1) PUnit.unit 1 = 0 ∧
    (productPoint ≫ coord P 2 2 1) PUnit.unit 1 = 3 := by
  constructor
  · rw [select_coord, productPoint, higherInfinitesimalsTuple.lift_coord]
    rfl
  · rw [productPoint, higherInfinitesimalsTuple.lift_coord]
    rfl

private def varyingEntry (i : Fin 2) : Bool ⟶ P :=
  ↾fun b a ↦ if b then value a i else 0

private theorem varyingWords (word : Fin 3 → Fin 2) : (∏ j, varyingEntry (word j)) = 0 := by
  apply ConcreteCategory.hom_ext
  intro b
  rw [Fin.prod_univ_three]
  funext a
  change (if b then value a (word 0) else 0) * (if b then value a (word 1) else 0) *
    (if b then value a (word 2) else 0) = 0
  cases b
  · simp
  · exact value_cubic a (word 0) (word 1) (word 2)

private def varyingPoint : Bool ⟶ L P :=
  higherInfinitesimalsTuple.lift P 2 2 varyingEntry varyingWords
private def atStage (b : Bool) : T ⟶ Bool := ↾fun _ ↦ b

example : (atStage true ≫ varyingPoint ≫ coord P 2 2 1) PUnit.unit 2 = 8 ∧
    (atStage false ≫ varyingPoint ≫ coord P 2 2 1) PUnit.unit 2 = 0 := by
  rw [varyingPoint, higherInfinitesimalsTuple.lift_coord]
  exact ⟨rfl, rfl⟩

private abbrev noFactors : Empty → Type := Empty.elim
private instance (a : Empty) : CommRing (noFactors a) := a.elim
private abbrev noRings (a : Empty) : CommRingObjCat Type := CommRingObjCat.mk (noFactors a)
private abbrev emptyCarrier := ∀ a, noFactors a
private abbrev emptyProjection (a : Empty) : emptyCarrier ⟶ noFactors a := ↾fun x ↦ x a
private instance (a : Empty) : IsRingHom (emptyProjection a) := a.elim
private def emptyProj (a : Empty) : CommRingObjCat.mk emptyCarrier ⟶ noRings a :=
  ⟨emptyProjection a⟩
private abbrev emptyComparison : L emptyCarrier ≅ ∏ᶜ (fun a : Empty ↦ L (noFactors a)) :=
  indexedProductRingIso 2 2 emptyProj (Types.productLimitCone noFactors).isLimit

private def emptyFamily : T ⟶ ∏ᶜ (fun a : Empty ↦ L (noFactors a)) :=
  Pi.lift (fun a : Empty ↦ a.elim)

example : ∃ x : T ⟶ L emptyCarrier, ∀ y : T ⟶ L emptyCarrier, y = x := by
  refine ⟨emptyFamily ≫ emptyComparison.inv, fun y ↦ ?_⟩
  apply higherInfinitesimalsTuple.hom_ext emptyCarrier 2 2
  intro i
  apply ConcreteCategory.hom_ext
  intro point
  funext a
  exact a.elim

end HigherTupleIndexedProductRingTest
