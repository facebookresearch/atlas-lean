/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleIndexedProductRetraction
import all
  MathlibExtTest.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleIndexedProductFiber

/-!
Two observations of one product-ring tuple detect different coordinates.
In contrast, repeating an observation of just one source label cannot
recover a distinct tuple at an unused label.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory higherInfinitesimalsTuple
open scoped RingObj CommRingObj

namespace HigherTupleIndexedProductRetractionTests

open HigherTupleIndexedProductFiberTests (Z P T D point values p hp project entry)
attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev single (_ : Bool) : Unit := ()
private abbrev occurrences (i : Unit) := {j : Bool // single j = i}
private abbrev H := occurrences () → Z
private abbrev Source := Unit → H
private abbrev sourceRings (_ : Unit) := CommRingObjCat.mk H
private abbrev targetRings (_ : Bool) := CommRingObjCat.mk Z
private abbrev sourcePr (i : Unit) := project (fun _ : Unit ↦ H) i
private abbrev sourceLim : IsLimit (Fan.mk (Source : Type) fun i ↦ (sourcePr i).hom) :=
  (Types.productLimitCone (fun _ : Unit ↦ H)).isLimit
private abbrev observation (j : Bool) := project (fun _ : occurrences () ↦ Z) ⟨j, rfl⟩
private abbrev obsFamily (_ : occurrences ()) := D Z
private abbrev joint := indexedTupleJointMap (R := sourceRings) (S := targetRings)
  single observation 3 2 ()
private abbrev projections (j : occurrences ()) := project (fun _ : occurrences () ↦ Z) j
private abbrev jointLim : IsLimit (Fan.mk (H : Type) fun j ↦ (projections j).hom) :=
  (Types.productLimitCone (fun _ : occurrences () ↦ Z)).isLimit
private abbrev comparison : D H ≅ ∏ᶜ obsFamily := indexedProductRingIso 3 2 projections jointLim

private theorem jointLeg (j : occurrences ()) : joint ≫ Pi.π obsFamily j =
    map 3 2 (projections j) := by
  obtain ⟨j, hj⟩ := j
  have he : (⟨j, hj⟩ : occurrences ()) = ⟨j, rfl⟩ := Subtype.ext rfl
  rw [he]
  simp only [indexedTupleJointMap, Pi.lift_comp_π, eqToHom_refl, Category.id_comp]

private theorem jointComparison : joint = comparison.hom := by
  apply Pi.hom_ext
  intro j
  exact (jointLeg j).trans (indexedProductRingIso_hom_π 3 2 projections jointLim j).symm

private def recovery (i : Unit) :
    SplitMono (indexedTupleJointMap (R := sourceRings) (S := targetRings)
      single observation 3 2 i) := by
  cases i
  refine ⟨comparison.inv, ?_⟩
  change joint ≫ comparison.inv = 𝟙 (D H)
  rw [jointComparison, comparison.hom_inv_id]

private abbrev carrier := indexedRingFactorMap id (fun j ↦ sourcePr (single j) ≫ observation j) p hp

example : IsSplitMono (map 3 2 carrier) :=
  (isSplitMono_indexedTupleFactorMap_iff (R := sourceRings) (S := targetRings)
    single observation 3 2 sourcePr p sourceLim hp).2 (fun i ↦ IsSplitMono.mk' (recovery i))

private def jointEntry (c : Fin 2) : T ⟶ H := ↾fun _ j ↦ values false j.val c
private theorem jointWords (word : Fin 4 → Fin 2) : ∏ j, jointEntry (word j) = 0 := by
  apply ConcreteCategory.ext_apply
  intro t
  rw [Fin.prod_univ_four]
  funext j
  exact HigherTupleIndexedProductFiberTests.vanishing false j.val
    (word 0) (word 1) (word 2) (word 3)
private abbrev jointPoint := lift H 3 2 jointEntry jointWords

private theorem observed (j : Bool) (c : Fin 2) :
    (jointPoint ≫ joint ≫ Pi.π obsFamily ⟨j, rfl⟩ ≫ coord Z 3 2 c) PUnit.unit =
      values false j c := by
  rw [← Category.assoc joint, jointLeg, map_coord, lift_coord_assoc]
  rfl

private theorem recovered (j : Bool) (c : Fin 2) :
    (jointPoint ≫ joint ≫ comparison.inv ≫ coord H 3 2 c ≫ (observation j).hom) PUnit.unit =
      values false j c := by
  rw [indexedProductRingIso_inv_coord_proj, ← Category.assoc joint, jointLeg,
    map_coord, lift_coord_assoc]
  rfl

/-- Both observations carry different values, and the native inverse recovers both. -/
example : (jointPoint ≫ joint ≫ Pi.π obsFamily ⟨false, rfl⟩ ≫ coord Z 3 2 0) PUnit.unit = 40 ∧
    (jointPoint ≫ joint ≫ Pi.π obsFamily ⟨true, rfl⟩ ≫ coord Z 3 2 0) PUnit.unit = 72 ∧
    (jointPoint ≫ joint ≫ comparison.inv ≫ coord H 3 2 0 ≫ (observation false).hom)
      PUnit.unit = 40 ∧
    (jointPoint ≫ joint ≫ comparison.inv ≫ coord H 3 2 0 ≫ (observation true).hom)
      PUnit.unit = 72 := by
  rw [observed false, observed true, recovered false, recovered true]
  decide

private def separateValues (j alt : Bool) (l : occurrences ()) (c : Fin 2) : Z :=
  values (if l.val = j then false else alt) true c
private def separateEntry (j alt : Bool) (c : Fin 2) : T ⟶ H :=
  ↾fun _ l ↦ separateValues j alt l c
private theorem separateWords (j alt : Bool) (w : Fin 4 → Fin 2) :
    ∏ a, separateEntry j alt (w a) = 0 := by
  apply ConcreteCategory.ext_apply
  intro t
  rw [Fin.prod_univ_four]
  funext l
  exact HigherTupleIndexedProductFiberTests.vanishing (if l.val = j then false else alt)
    true (w 0) (w 1) (w 2) (w 3)
private abbrev separatePoint (j alt : Bool) :=
  lift H 3 2 (separateEntry j alt) (separateWords j alt)

/-- Neither individual observation can recover the tuple, even though the joint map can. -/
example (j : Bool) : ¬IsSplitMono (map 3 2 (observation j)) := by
  rintro ⟨⟨retract⟩⟩
  have collision : separatePoint j false ≫ map 3 2 (observation j) =
      separatePoint j true ≫ map 3 2 (observation j) := by
    apply hom_ext Z 3 2
    intro c
    rw [Category.assoc, Category.assoc, map_coord, ← Category.assoc, ← Category.assoc,
      lift_coord, lift_coord]
    apply ConcreteCategory.ext_apply
    intro t
    change separateValues j false ⟨j, rfl⟩ c = separateValues j true ⟨j, rfl⟩ c
    simp only [separateValues, ite_true]
  have h := congrArg (fun z : T ⟶ D Z ↦ z ≫ retract.retraction) collision
  rw [Category.assoc, Category.assoc, retract.id, Category.comp_id, Category.comp_id] at h
  have read := congrArg (fun z : T ⟶ D H ↦ ((z ≫ coord H 3 2 0) PUnit.unit) ⟨!j, rfl⟩) h
  change ((separatePoint j false ≫ coord H 3 2 0) PUnit.unit) ⟨!j, rfl⟩ =
    ((separatePoint j true ≫ coord H 3 2 0) PUnit.unit) ⟨!j, rfl⟩ at read
  rw [lift_coord, lift_coord] at read
  have different : ∀ j, separateValues j false ⟨!j, rfl⟩ 0 ≠
      separateValues j true ⟨!j, rfl⟩ 0 := by decide
  exact different j read

private def carrierEntry (c : Fin 2) : T ⟶ Source := ↾fun t _ ↦ jointEntry c t
private theorem carrierWords (w : Fin 4 → Fin 2) : ∏ a, carrierEntry (w a) = 0 := by
  apply ConcreteCategory.ext_apply
  intro t
  funext i
  exact ConcreteCategory.congr_hom (jointWords w) t
private abbrev carrierPoint := lift Source 3 2 carrierEntry carrierWords

private theorem carrierRead (j : Bool) (c : Fin 2) :
    (carrierPoint ≫ map 3 2 carrier ≫ coord P 3 2 c ≫ (p j).hom) PUnit.unit = values false j c := by
  rw [map_coord_assoc, lift_coord_assoc]
  change (carrierEntry c ≫ Fan.IsLimit.lift hp (fun j ↦ (sourcePr () ≫ observation j).hom) ≫
    (Fan.mk (P : Type) (fun j ↦ (p j).hom)).proj j) PUnit.unit = _
  rw [Fan.IsLimit.fac]
  rfl

example : (carrierPoint ≫ map 3 2 carrier ≫ coord P 3 2 0 ≫ (p false).hom) PUnit.unit = 40 ∧
    (carrierPoint ≫ map 3 2 carrier ≫ coord P 3 2 0 ≫ (p true).hom) PUnit.unit = 72 :=
  ⟨(carrierRead false 0).trans (by decide), (carrierRead true 0).trans (by decide)⟩

private abbrev repeatLabel (_ : Bool) : Bool := false
private abbrev identity (_ : Bool) : CommRingObjCat.mk Z ⟶ CommRingObjCat.mk Z := 𝟙 _
private abbrev repeatedRing := indexedRingFactorMap id
  (fun j ↦ p (repeatLabel j) ≫ identity j) p hp

private theorem repeatedRead (alt : Bool) (j : Bool) (c : Fin 2) :
    (point alt ≫ map 3 2 repeatedRing ≫ coord P 3 2 c ≫ (p j).hom) PUnit.unit =
      values alt false c := by
  rw [map_coord_assoc, point, lift_coord_assoc]
  change (entry alt c ≫ Fan.IsLimit.lift hp (fun j ↦ (p false ≫ identity j).hom) ≫
    (Fan.mk (P : Type) fun j ↦ (p j).hom).proj j) PUnit.unit = _
  rw [Fan.IsLimit.fac]
  rfl

private theorem collision :
    point false ≫ map 3 2 repeatedRing = point true ≫ map 3 2 repeatedRing := by
  apply hom_ext P 3 2
  intro c
  apply ConcreteCategory.ext_apply
  intro t
  cases t
  funext j
  change (point false ≫ map 3 2 repeatedRing ≫ coord P 3 2 c ≫ (p j).hom) PUnit.unit =
    (point true ≫ map 3 2 repeatedRing ≫ coord P 3 2 c ≫ (p j).hom) PUnit.unit
  rw [repeatedRead, repeatedRead]
  rfl

/-- No retraction can distinguish the original lifts at the unused label. -/
example : ¬IsSplitMono (map 3 2 repeatedRing) := by
  rintro ⟨⟨retract⟩⟩
  have h := congrArg (fun z : T ⟶ D P ↦ z ≫ retract.retraction) collision
  rw [Category.assoc, Category.assoc, retract.id, Category.comp_id, Category.comp_id] at h
  have hc := congrArg (fun z : T ⟶ D P ↦ ((z ≫ coord P 3 2 0) PUnit.unit) true) h
  simp only [point, lift_coord] at hc
  exact (by decide : values false true 0 ≠ values true true 0) hc

end HigherTupleIndexedProductRetractionTests
