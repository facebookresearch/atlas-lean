/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleRingMap
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Data.ZMod.Basic

/-! # Ring change and repeated coordinates over `ZMod 8` and `ZMod 4` -/

noncomputable section

open CategoryTheory Limits MonoidalCategory
open scoped CommRingObj RingObj

namespace HigherTupleRingMapTest

open higherInfinitesimalsTuple (coord select select_coord map_coord map_select)

attribute [local instance] PointwiseRingTest.typeCommRingObj

private def asInternal {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) :
    CommRingObjCat.mk A ⟶ CommRingObjCat.mk B where
  hom := ↾fun x ↦ f x
  isRingHom :=
    { zero_hom := by apply ConcreteCategory.hom_ext; exact fun _ ↦ f.map_zero
      one_hom := by apply ConcreteCategory.hom_ext; exact fun _ ↦ f.map_one
      add_hom := by apply ConcreteCategory.hom_ext; exact fun p ↦ f.map_add p.1 p.2
      mul_hom := by apply ConcreteCategory.hom_ext; exact fun p ↦ f.map_mul p.1 p.2 }

private abbrev R := CommRingObjCat.mk (ZMod 8 : Type)
private abbrev S := CommRingObjCat.mk (ZMod 4 : Type)
private abbrev U := CommRingObjCat.mk (ZMod 2 : Type)
private def reduce : R ⟶ S := asInternal (ZMod.castHom (by decide : 4 ∣ 8) (ZMod 4))
private def reduceAgain : S ⟶ U := asInternal (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2))
private abbrev D (A : Type) [CommRing A] := higherInfinitesimalsTuple A 2 2
private abbrev T := 𝟙_ Type
private def value (j : Fin 2) : ZMod 8 := if j = 0 then 2 else 0
private def entries (j : Fin 2) : T ⟶ ZMod 8 := ↾fun _ ↦ value j

private theorem tuple_equations (word : Fin 3 → Fin 2) : (∏ j, entries (word j)) = 0 := by
  apply ConcreteCategory.hom_ext
  intro t
  rw [Fin.prod_univ_three]
  change value (word 0) * value (word 1) * value (word 2) = 0
  have indices (j : Fin 2) : j = 0 ∨ j = 1 := by fin_cases j <;> decide
  rcases indices (word 0) with h₀ | h₀ <;> rcases indices (word 1) with h₁ | h₁ <;>
    rcases indices (word 2) with h₂ | h₂ <;> rw [h₀, h₁, h₂] <;> decide

private def point : T ⟶ D (ZMod 8) := higherInfinitesimalsTuple.lift _ 2 2 entries tuple_equations
private def read {A : Type} [CommRing A] (p : T ⟶ D A) (j : Fin 2) : A :=
  (p ≫ coord A 2 2 j) PUnit.unit

private theorem read_point (j : Fin 2) : read point j = value j :=
  ConcreteCategory.congr_hom
    (higherInfinitesimalsTuple.lift_coord _ 2 2 entries tuple_equations j) PUnit.unit

private abbrev repeatFirst : Fin 2 → Fin 2 := fun _ ↦ 0
private abbrev reduced : T ⟶ D (ZMod 4) := point ≫ higherInfinitesimalsTuple.map 2 2 reduce

private theorem read_reduced (j : Fin 2) : read reduced j = reduce.hom (value j) := by
  unfold read reduced
  rw [Category.assoc, map_coord, ← Category.assoc]
  exact congrArg reduce.hom (read_point j)

example : read reduced 0 = 2 ∧ read reduced 1 = 0 := by
  simp only [read_reduced]
  decide

private abbrev repeated : T ⟶ D (ZMod 8) := point ≫ select (ZMod 8) 2 repeatFirst
private abbrev mapThenRepeat : T ⟶ D (ZMod 4) := reduced ≫ select (ZMod 4) 2 repeatFirst
private abbrev repeatThenMap : T ⟶ D (ZMod 4) := repeated ≫ higherInfinitesimalsTuple.map 2 2 reduce

private theorem compare_paths : mapThenRepeat = repeatThenMap := by
  let left := select (ZMod 8) 2 repeatFirst
  let right := select (ZMod 4) 2 repeatFirst
  let g := higherInfinitesimalsTuple.map 2 2 reduce
  exact (Category.assoc point g right).trans
    ((congrArg (point ≫ ·) (map_select 2 2 reduce repeatFirst)).trans
      (Category.assoc point left g).symm)

private def mixed {A : Type} [CommRing A] (p : T ⟶ D A) : A := read p 0 * read p 1

private theorem repeated_mixed : mixed repeated = 4 := by
  simp only [mixed, read, repeated, Category.assoc, select_coord]
  change read point 0 * read point 0 = 4
  rw [read_point]
  decide

example : mixed repeated ≠ 0 := by rw [repeated_mixed]; decide

private theorem map_then_repeat_read (j : Fin 2) : read mapThenRepeat j = 2 := by
  unfold read mapThenRepeat
  rw [Category.assoc, select_coord]
  change read reduced 0 = 2
  rw [read_reduced]
  decide

example (j : Fin 2) : read mapThenRepeat j = 2 ∧ read repeatThenMap j = 2 :=
  ⟨map_then_repeat_read j,
    (congrArg (fun p ↦ read p j) compare_paths).symm.trans (map_then_repeat_read j)⟩

private theorem map_then_repeat_mixed : mixed mapThenRepeat = 0 := by
  change read mapThenRepeat 0 * read mapThenRepeat 1 = 0
  rw [map_then_repeat_read 0, map_then_repeat_read 1]
  decide

example : mixed mapThenRepeat = 0 ∧ mixed repeatThenMap = 0 :=
  ⟨map_then_repeat_mixed, (congrArg mixed compare_paths).symm.trans map_then_repeat_mixed⟩

example : point ≫ higherInfinitesimalsTuple.map 2 2 (𝟙 R) = point := by
  rw [higherInfinitesimalsTuple.map_id, Category.comp_id]

example : point ≫ higherInfinitesimalsTuple.map 2 2 (reduce ≫ reduceAgain) =
    reduced ≫ higherInfinitesimalsTuple.map 2 2 reduceAgain := by
  rw [higherInfinitesimalsTuple.map_comp, ← Category.assoc]

end HigherTupleRingMapTest
