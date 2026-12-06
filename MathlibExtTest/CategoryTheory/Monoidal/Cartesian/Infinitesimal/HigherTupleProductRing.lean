/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleProductRing
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Data.ZMod.Basic

/-!
# Higher tuples over a product of residue rings

The order-two tuples `(2,6)` over `ZMod 8` and `(0,3)` over `ZMod 27` have vanishing cubic
monomials but nonzero quadratic monomials. The comparison combines them in the product ring
without losing either of those quadratic coordinates.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory
open CartesianMonoidalCategory (fst snd tensorProductIsBinaryProduct)
open scoped CommRingObj RingObj

namespace HigherTupleProductRingTest

open higherInfinitesimalsTuple (coord productRingIso productRingIso_hom_fst productRingIso_hom_snd
  productRingIso_inv_map_fst_assoc productRingIso_inv_map_snd_assoc)

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev Left := ZMod 8
private abbrev Right := ZMod 27
private abbrev Both := Left × Right
private abbrev L (A : Type) [CommRing A] := higherInfinitesimalsTuple A 2 2
private abbrev T := 𝟙_ Type

private abbrev leftProjection : Both ⟶ Left := fst Left Right
private abbrev rightProjection : Both ⟶ Right := snd Left Right

private instance : IsRingHom leftProjection where
  zero_hom := rfl
  one_hom := rfl
  add_hom := rfl
  mul_hom := rfl

private instance : IsRingHom rightProjection where
  zero_hom := rfl
  one_hom := rfl
  add_hom := rfl
  mul_hom := rfl

private def leftRingMap : CommRingObjCat.mk Both ⟶ CommRingObjCat.mk Left := ⟨leftProjection⟩
private def rightRingMap : CommRingObjCat.mk Both ⟶ CommRingObjCat.mk Right := ⟨rightProjection⟩

private abbrev carrierProduct := tensorProductIsBinaryProduct (Left : Type) Right
private abbrev comparison : L Both ≅ L Left ⊗ L Right :=
  productRingIso 2 2 leftRingMap rightRingMap carrierProduct

private def leftValue (i : Fin 2) : Left := if i = 0 then 2 else 6
private def rightValue (i : Fin 2) : Right := if i = 0 then 0 else 3
private def leftEntry (i : Fin 2) : T ⟶ Left := ↾fun _ ↦ leftValue i
private def rightEntry (i : Fin 2) : T ⟶ Right := ↾fun _ ↦ rightValue i

private theorem leftEquations (word : Fin 3 → Fin 2) : (∏ j, leftEntry (word j)) = 0 := by
  apply ConcreteCategory.hom_ext
  intro stage
  rw [Fin.prod_univ_three]
  change leftValue (word 0) * leftValue (word 1) * leftValue (word 2) = 0
  have all : ∀ a b c : Fin 2, leftValue a * leftValue b * leftValue c = 0 := by decide
  exact all (word 0) (word 1) (word 2)

private theorem rightEquations (word : Fin 3 → Fin 2) : (∏ j, rightEntry (word j)) = 0 := by
  apply ConcreteCategory.hom_ext
  intro stage
  rw [Fin.prod_univ_three]
  change rightValue (word 0) * rightValue (word 1) * rightValue (word 2) = 0
  have all : ∀ a b c : Fin 2, rightValue a * rightValue b * rightValue c = 0 := by decide
  exact all (word 0) (word 1) (word 2)

private def leftPoint : T ⟶ L Left := higherInfinitesimalsTuple.lift _ 2 2 leftEntry leftEquations
private def rightPoint : T ⟶ L Right :=
  higherInfinitesimalsTuple.lift _ 2 2 rightEntry rightEquations
private def pairPoint : T ⟶ L Left ⊗ L Right := CartesianMonoidalCategory.lift leftPoint rightPoint
private def mergedPoint : T ⟶ L Both := pairPoint ≫ comparison.inv

private theorem readLeft (i : Fin 2) :
    (mergedPoint ≫ coord Both 2 2 i ≫ leftProjection) PUnit.unit = leftValue i := by
  change (mergedPoint ≫ coord Both 2 2 i ≫ leftRingMap.hom) PUnit.unit = _
  have hi : higherInfinitesimalsTuple.map 2 2 leftRingMap ≫ coord Left 2 2 i =
      coord Both 2 2 i ≫ leftRingMap.hom := higherInfinitesimalsTuple.map_coord 2 2 leftRingMap i
  have hj : comparison.inv ≫ higherInfinitesimalsTuple.map 2 2 leftRingMap ≫ coord Left 2 2 i =
      fst (L Left) (L Right) ≫ coord Left 2 2 i :=
    productRingIso_inv_map_fst_assoc 2 2 leftRingMap rightRingMap carrierProduct _
  rw [← hi, mergedPoint, Category.assoc, hj]
  change (pairPoint ≫ fst _ _ ≫ coord Left 2 2 i) PUnit.unit = _
  rw [pairPoint, CartesianMonoidalCategory.lift_fst_assoc, leftPoint,
    higherInfinitesimalsTuple.lift_coord]
  rfl

private theorem readRight (i : Fin 2) :
    (mergedPoint ≫ coord Both 2 2 i ≫ rightProjection) PUnit.unit = rightValue i := by
  change (mergedPoint ≫ coord Both 2 2 i ≫ rightRingMap.hom) PUnit.unit = _
  have hi : higherInfinitesimalsTuple.map 2 2 rightRingMap ≫ coord Right 2 2 i =
      coord Both 2 2 i ≫ rightRingMap.hom := higherInfinitesimalsTuple.map_coord 2 2 rightRingMap i
  have hj : comparison.inv ≫ higherInfinitesimalsTuple.map 2 2 rightRingMap ≫ coord Right 2 2 i =
      snd (L Left) (L Right) ≫ coord Right 2 2 i :=
    productRingIso_inv_map_snd_assoc 2 2 leftRingMap rightRingMap carrierProduct _
  rw [← hi, mergedPoint, Category.assoc, hj]
  change (pairPoint ≫ snd _ _ ≫ coord Right 2 2 i) PUnit.unit = _
  rw [pairPoint, CartesianMonoidalCategory.lift_snd_assoc, rightPoint,
    higherInfinitesimalsTuple.lift_coord]
  rfl

example : (mergedPoint ≫ coord Both 2 2 0) PUnit.unit = ((2 : Left), (0 : Right)) :=
  Prod.ext (readLeft 0) (readRight 0)

example : (mergedPoint ≫ coord Both 2 2 1) PUnit.unit = ((6 : Left), (3 : Right)) :=
  Prod.ext (readLeft 1) (readRight 1)

example :
    (mergedPoint ≫ coord Both 2 2 0 ≫ leftProjection) PUnit.unit *
      (mergedPoint ≫ coord Both 2 2 1 ≫ leftProjection) PUnit.unit ≠ 0 := by
  rw [readLeft, readLeft]
  decide

example : ((mergedPoint ≫ coord Both 2 2 1 ≫ rightProjection) PUnit.unit) ^ 2 ≠ 0 := by
  rw [readRight]
  decide

example : mergedPoint ≫ comparison.hom = pairPoint := by
  rw [mergedPoint, Category.assoc, Iso.inv_hom_id, Category.comp_id]

example (x : T ⟶ L Both) : x ≫ comparison.hom ≫ comparison.inv = x := by
  rw [Iso.hom_inv_id, Category.comp_id]

example : comparison.hom ≫ fst _ _ = higherInfinitesimalsTuple.map 2 2 leftRingMap :=
  productRingIso_hom_fst 2 2 leftRingMap rightRingMap carrierProduct

example : comparison.hom ≫ snd _ _ = higherInfinitesimalsTuple.map 2 2 rightRingMap :=
  productRingIso_hom_snd 2 2 leftRingMap rightRingMap carrierProduct

end HigherTupleProductRingTest
