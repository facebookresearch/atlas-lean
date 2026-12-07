/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleIndexedProductBlocks
import all MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleIndexedProductRing
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Data.ZMod.Basic

/-! The three blocks have two, one, and zero factors. Their order-two tuples retain
mixed quadratic words even though every cubic word vanishes. -/

noncomputable section

open CategoryTheory Limits MonoidalCategory higherInfinitesimalsTuple
open scoped CommRingObj RingObj

namespace HigherTupleIndexedProductBlocksTest

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev A := ZMod 64
private abbrev I := Fin 3
private abbrev J (i : I) := Fin (![2, 1, 0] i)
private abbrev K := Σ i, J i
private abbrev U (i : I) := J i → A
private abbrev Grouped := ∀ i, U i
private abbrev Flat := K → A
private abbrev T := 𝟙_ Type
private abbrev L (X : Type) [CommRing X] := higherInfinitesimalsTuple X 2 2

private abbrev projection {I : Type} (X : I → Type) (i : I) : (∀ j, X j) ⟶ X i :=
  ↾fun v ↦ v i
private instance {I : Type} (X : I → Type) [∀ i, CommRing (X i)] (i : I) :
    IsRingHom (projection X i) where
  zero_hom := rfl
  one_hom := rfl
  add_hom := rfl
  mul_hom := rfl

private def proj {I : Type} (X : I → Type) [∀ i, CommRing (X i)] (i : I) :
    CommRingObjCat.mk (∀ j, X j) ⟶ CommRingObjCat.mk (X i) := ⟨projection X i⟩
private abbrev q := proj U
private abbrev p (i : I) := proj (fun _ : J i ↦ A)
private abbrev r := proj (fun _ : K ↦ A)
private abbrev hq := (Types.productLimitCone U).isLimit
private abbrev hp (i : I) := (Types.productLimitCone (fun _ : J i ↦ A)).isLimit
private abbrev hr := (Types.productLimitCone (fun _ : K ↦ A)).isLimit
private abbrev ringIso := indexedRingBlockIso q p r hq hp hr

private abbrev a : K := ⟨0, ⟨0, by decide⟩⟩
private abbrev b : K := ⟨0, ⟨1, by decide⟩⟩
private abbrev c : K := ⟨1, ⟨0, by decide⟩⟩
private def firstValue (s : K) (i : Fin 2) : A :=
  if s.1 = 0 then (if s.2.val = 0 then (if i = 0 then 4 else 12) else 8) else
    (if i = 0 then 12 else 20)
private def nextValue (s : K) (i : Fin 2) : A :=
  if s.1 = 0 then (if s.2.val = 0 then (if i = 0 then 4 else 20) else 16) else
    (if i = 0 then 20 else 28)

private theorem firstCubic : ∀ (s : K) (i j l : Fin 2),
    firstValue s i * firstValue s j * firstValue s l = 0 := by decide
private theorem nextCubic : ∀ (s : K) (i j l : Fin 2),
    nextValue s i * nextValue s j * nextValue s l = 0 := by decide

private def groupedEntry (i : Fin 2) : T ⟶ Grouped := ↾fun _ j k ↦ firstValue ⟨j, k⟩ i
private def flatEntry (i : Fin 2) : T ⟶ Flat := ↾fun _ s ↦ nextValue s i
private theorem groupedWords (word : Fin 3 → Fin 2) : (∏ j, groupedEntry (word j)) = 0 := by
  apply ConcreteCategory.hom_ext
  intro _
  rw [Fin.prod_univ_three]
  funext i j
  exact firstCubic ⟨i, j⟩ (word 0) (word 1) (word 2)
private theorem flatWords (word : Fin 3 → Fin 2) : (∏ j, flatEntry (word j)) = 0 := by
  apply ConcreteCategory.hom_ext
  intro _
  rw [Fin.prod_univ_three]
  funext s
  exact nextCubic s (word 0) (word 1) (word 2)
private def groupedPoint : T ⟶ L Grouped := lift Grouped 2 2 groupedEntry groupedWords
private def flatPoint : T ⟶ L Flat := lift Flat 2 2 flatEntry flatWords

private theorem ringForward (v : Grouped) (s : K) : ringIso.hom.hom v s = v s.1 s.2 := rfl
private theorem ringBackward (v : Flat) (i : I) (j : J i) :
    ringIso.inv.hom v i j = v ⟨i, j⟩ := rfl

example : ringIso.hom.hom (groupedEntry 1 PUnit.unit) b = 8 ∧
    ringIso.hom.hom (groupedEntry 1 PUnit.unit) c = 20 := by
  exact ⟨ringForward _ b, ringForward _ c⟩

example : ringIso.inv.hom (flatEntry 1 PUnit.unit) 0 a.2 = 20 ∧
    ringIso.inv.hom (flatEntry 1 PUnit.unit) 1 c.2 = 28 := by
  exact ⟨ringBackward _ 0 a.2, ringBackward _ 1 c.2⟩

example : ringIso.inv.hom (flatEntry 1 PUnit.unit) 2 = fun j ↦ j.elim0 := by
  funext j
  exact j.elim0

private theorem readInverseTuple (s : K) (i : Fin 2) :
    (flatPoint ≫ map 2 2 ringIso.inv ≫ coord Grouped 2 2 i) PUnit.unit s.1 s.2 =
      nextValue s i := by
  rw [higherInfinitesimalsTuple.map_coord, flatPoint, higherInfinitesimalsTuple.lift_coord_assoc]
  exact ringBackward (flatEntry i PUnit.unit) s.1 s.2

example : (flatPoint ≫ map 2 2 ringIso.inv ≫ coord Grouped 2 2 0) PUnit.unit a.1 a.2 *
    (flatPoint ≫ map 2 2 ringIso.inv ≫ coord Grouped 2 2 1) PUnit.unit a.1 a.2 = 16 := by
  rw [readInverseTuple a 0, readInverseTuple a 1]
  decide

private abbrev flatComparison := indexedProductRingIso 2 2 r hr
private abbrev outerComparison := indexedProductRingIso 2 2 q hq
private abbrev innerComparison (i : I) := indexedProductRingIso 2 2 (p i) (hp i)
private abbrev flatten := piPiIso J (fun _ _ ↦ L A)
private abbrev factors : K → Type := fun _ ↦ L A

private abbrev viaRing : L Grouped ⟶ ∏ᶜ factors := map 2 2 ringIso.hom ≫ flatComparison.hom
private abbrev viaBlocks : L Grouped ⟶ ∏ᶜ factors :=
  outerComparison.hom ≫ Limits.Pi.map (fun i ↦ (innerComparison i).hom) ≫ flatten.hom

private theorem readViaRing (s : K) (i : Fin 2) :
    (groupedPoint ≫ viaRing ≫ Pi.π factors s ≫ coord A 2 2 i) PUnit.unit = firstValue s i := by
  change (groupedPoint ≫ map 2 2 ringIso.hom ≫ flatComparison.hom ≫
    Pi.π factors s ≫ coord A 2 2 i) PUnit.unit = _
  unfold flatComparison indexedProductRingIso
  rw [Pi.lift_comp_π_assoc, higherInfinitesimalsTuple.map_coord,
    higherInfinitesimalsTuple.map_coord_assoc, groupedPoint,
    higherInfinitesimalsTuple.lift_coord_assoc]
  exact ringForward (groupedEntry i PUnit.unit) s

private theorem readViaBlocks (s : K) (i : Fin 2) :
    (groupedPoint ≫ viaBlocks ≫ Pi.π factors s ≫ coord A 2 2 i) PUnit.unit = firstValue s i := by
  change (groupedPoint ≫ outerComparison.hom ≫ Limits.Pi.map (fun j ↦ (innerComparison j).hom) ≫
    flatten.hom ≫ Pi.π factors s ≫ coord A 2 2 i) PUnit.unit = _
  have hh : flatten.hom ≫ Pi.π factors s =
      Pi.π (fun j ↦ ∏ᶜ fun _ : J j ↦ L A) s.1 ≫ Pi.π (fun _ : J s.1 ↦ L A) s.2 :=
    Pi.lift_comp_π _ s
  rw [← Category.assoc flatten.hom, hh, Category.assoc,
    Limits.Pi.map_π_assoc]
  unfold outerComparison innerComparison indexedProductRingIso
  rw [Pi.lift_comp_π_assoc, Pi.lift_comp_π_assoc, higherInfinitesimalsTuple.map_coord,
    higherInfinitesimalsTuple.map_coord_assoc, groupedPoint,
    higherInfinitesimalsTuple.lift_coord_assoc]
  rfl

example : (groupedPoint ≫ viaRing ≫ Pi.π factors b ≫ coord A 2 2 1) PUnit.unit = 8 ∧
    (groupedPoint ≫ viaRing ≫ Pi.π factors c ≫ coord A 2 2 1) PUnit.unit = 20 ∧
    (groupedPoint ≫ viaRing ≫ Pi.π factors a ≫ coord A 2 2 0) PUnit.unit *
      (groupedPoint ≫ viaRing ≫ Pi.π factors a ≫ coord A 2 2 1) PUnit.unit = 48 := by
  simp only [readViaRing]
  decide

example : (groupedPoint ≫ viaBlocks ≫ Pi.π factors b ≫ coord A 2 2 1) PUnit.unit = 8 ∧
    (groupedPoint ≫ viaBlocks ≫ Pi.π factors c ≫ coord A 2 2 1) PUnit.unit = 20 ∧
    (groupedPoint ≫ viaBlocks ≫ Pi.π factors a ≫ coord A 2 2 0) PUnit.unit *
      (groupedPoint ≫ viaBlocks ≫ Pi.π factors a ≫ coord A 2 2 1) PUnit.unit = 48 := by
  simp only [readViaBlocks]
  decide

private abbrev beforeFlatten : L Grouped ⟶ ∏ᶜ fun i ↦ ∏ᶜ fun _ : J i ↦ L A :=
  outerComparison.hom ≫ Limits.Pi.map (fun i ↦ (innerComparison i).hom)

example : groupedPoint ≫ beforeFlatten ≫ Pi.π (fun i ↦ ∏ᶜ fun _ : J i ↦ L A) 2 =
    Pi.lift (fun j : J 2 ↦ j.elim0) := by
  apply Pi.hom_ext
  intro j
  exact j.elim0

example : viaRing = viaBlocks := indexedRingBlockIso_tupleComparison q p r hq hp hr 2 2

end HigherTupleIndexedProductBlocksTest
