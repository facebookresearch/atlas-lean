/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleScalarAction
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Data.ZMod.Basic

/-!
# Scaling an order-two tuple and repeating a coordinate

Over `ZMod 24`, the tuple `(6,0)` has vanishing cubic words but a nonzero square.
Scaling by `3` changes its first coordinate to `18`. Repeating that coordinate gives a
nonzero mixed product, both before and after reduction to `ZMod 8`.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory
open scoped CommRingObj RingObj MonObj

namespace HigherTupleScalarActionTest

open higherInfinitesimalsTuple (coord scale select lift_scale_coord select_coord map_coord
  scale_select scale_map)

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev Source := ZMod 24
private abbrev Target := ZMod 8
private abbrev T := 𝟙_ Type
private abbrev D (A : Type) [CommRing A] := higherInfinitesimalsTuple A 2 2

private def asInternal {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) :
    CommRingObjCat.mk A ⟶ CommRingObjCat.mk B where
  hom := ↾fun x ↦ f x
  isRingHom :=
    { zero_hom := ConcreteCategory.hom_ext _ _ (fun _ ↦ f.map_zero)
      one_hom := ConcreteCategory.hom_ext _ _ (fun _ ↦ f.map_one)
      add_hom := ConcreteCategory.hom_ext _ _ (fun p ↦ f.map_add p.1 p.2)
      mul_hom := ConcreteCategory.hom_ext _ _ (fun p ↦ f.map_mul p.1 p.2) }

private abbrev quotient : Source →+* Target := ZMod.castHom (by decide : 8 ∣ 24) Target
private abbrev reduce := asInternal quotient
private abbrev reduceTuple : D Source ⟶ D Target := higherInfinitesimalsTuple.map 2 2 reduce
private abbrev repeatFirst : Fin 2 → Fin 2 := fun _ ↦ 0

private def value (i : Fin 2) : Source := if i = 0 then 6 else 0
private def entry (i : Fin 2) : T ⟶ Source := ↾fun _ ↦ value i

private theorem cubic (word : Fin 3 → Fin 2) : (∏ j, entry (word j)) = 0 := by
  apply ConcreteCategory.hom_ext
  intro stage
  rw [Fin.prod_univ_three]
  have h : ∀ a b c : Fin 2, value a * value b * value c = 0 := by decide
  exact h (word 0) (word 1) (word 2)

private def point : T ⟶ D Source := higherInfinitesimalsTuple.lift Source 2 2 entry cubic

private def read {A : Type} [CommRing A] (p : T ⟶ D A) (i : Fin 2) : A :=
  (p ≫ coord A 2 2 i) PUnit.unit

private theorem readPoint (i : Fin 2) : read point i = value i :=
  ConcreteCategory.congr_hom (higherInfinitesimalsTuple.lift_coord Source 2 2 entry cubic i)
    PUnit.unit

private def act {A : Type} [CommRing A] (r : T ⟶ A) (p : T ⟶ D A) : T ⟶ D A :=
  CartesianMonoidalCategory.lift r p ≫ scale A 2 2

private theorem readAct {A : Type} [CommRing A] (r : T ⟶ A) (p : T ⟶ D A) (i : Fin 2) :
    read (act r p) i = r PUnit.unit * read p i := by
  unfold read act
  rw [Category.assoc, lift_scale_coord]
  rfl

private theorem readRepeat {A : Type} [CommRing A] (p : T ⟶ D A) (i : Fin 2) :
    read (p ≫ select A 2 repeatFirst) i = read p 0 := by
  simp only [read, Category.assoc, select_coord]

private theorem readReduce (p : T ⟶ D Source) (i : Fin 2) :
    read (p ≫ reduceTuple) i = quotient (read p i) := by
  have h : reduceTuple ≫ coord Target 2 2 i = coord Source 2 2 i ≫ reduce.hom :=
    map_coord 2 2 reduce i
  rw [read, Category.assoc, h]
  rfl

private def three : T ⟶ Source := ↾fun _ ↦ 3
private abbrev scaled := act three point
private abbrev scaledThenRepeat := scaled ≫ select Source 2 repeatFirst
private abbrev repeatedThenScale := act three (point ≫ select Source 2 repeatFirst)

example : read scaled 0 ≠ read point 0 := by
  rw [readAct, readPoint]
  decide

example : read scaledThenRepeat 1 ≠ read scaled 1 := by
  rw [readRepeat, readAct, readAct, readPoint, readPoint]
  decide

private theorem selectionPaths : scaledThenRepeat = repeatedThenScale := by
  unfold scaledThenRepeat scaled repeatedThenScale act
  rw [Category.assoc, scale_select, CartesianMonoidalCategory.lift_whiskerLeft_assoc]

example : read scaledThenRepeat 0 * read repeatedThenScale 1 = 12 := by
  rw [← selectionPaths, readRepeat, readRepeat, readAct, readPoint]
  decide

example : (read scaledThenRepeat 1) ^ 2 ≠ 0 := by
  rw [readRepeat, readAct, readPoint]
  decide

private theorem ringPaths : scaledThenRepeat ≫ reduceTuple =
    act (three ≫ reduce.hom) ((point ≫ select Source 2 repeatFirst) ≫ reduceTuple) := by
  rw [selectionPaths]
  unfold repeatedThenScale act
  have h : scale Source 2 2 ≫ reduceTuple = (reduce.hom ⊗ₘ reduceTuple) ≫ scale Target 2 2 :=
    scale_map 2 2 reduce
  rw [Category.assoc, h, CartesianMonoidalCategory.lift_map_assoc]

example (i : Fin 2) :
    read (act (three ≫ reduce.hom)
      ((point ≫ select Source 2 repeatFirst) ≫ reduceTuple)) i = 2 := by
  rw [← ringPaths, readReduce, readRepeat, readAct, readPoint]
  decide

example : (read (scaledThenRepeat ≫ reduceTuple) 1) ^ 2 ≠ 0 := by
  rw [readReduce, readRepeat, readAct, readPoint]
  decide

end HigherTupleScalarActionTest
