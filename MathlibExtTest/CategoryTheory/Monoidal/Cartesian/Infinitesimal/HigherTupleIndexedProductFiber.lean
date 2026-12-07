/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleIndexedProductFiber
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Data.ZMod.Basic

/-!
Two distinct reductions select the same input factor. Its two coordinates have
nonzero mixed product in each target ring. The omitted factor can instead take
coordinates `(72, 24)` or `(104, 24)` in the same fiber.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory higherInfinitesimalsTuple
open scoped RingObj CommRingObj

namespace HigherTupleIndexedProductFiberTests

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev J := Fin 2
private abbrev Z := ZMod 1024
private def modulus : J → ℕ := ![512, 128]
private abbrev TargetRing (j : J) := ZMod (modulus j)
private abbrev P := Bool → Z
private abbrev Q := ∀ j, TargetRing j
private abbrev T := 𝟙_ Type
private abbrev D (A : Type) [CommRing A] := higherInfinitesimalsTuple A 3 2
private abbrev Sources : Bool → Type := fun _ ↦ D Z
private abbrev Targets : J → Type := fun j ↦ D (TargetRing j)
private def choose (_ : J) := false

private def project {I : Type} (F : I → Type) [∀ i, CommRing (F i)] (i : I) :
    CommRingObjCat.mk (∀ j, F j) ⟶ CommRingObjCat.mk (F i) where
  hom := ↾fun x ↦ x i
  isRingHom := { zero_hom := rfl, one_hom := rfl, add_hom := rfl, mul_hom := rfl }

private abbrev p (i : Bool) := project (fun _ : Bool ↦ Z) i
private abbrev q (j : J) := project TargetRing j
private abbrev hp : IsLimit (Fan.mk (P : Type) fun i ↦ (p i).hom) :=
  (Types.productLimitCone (fun _ : Bool ↦ Z)).isLimit
private abbrev hq : IsLimit (Fan.mk (Q : Type) fun j ↦ (q j).hom) :=
  (Types.productLimitCone TargetRing).isLimit

private theorem modulus_dvd : ∀ j, modulus j ∣ 1024 := by decide
private def reduction (j : J) : Z →+* TargetRing j :=
  ZMod.castHom (modulus_dvd j) (TargetRing j)

private def ringMap (j : J) : CommRingObjCat.mk Z ⟶ CommRingObjCat.mk (TargetRing j) where
  hom := ↾fun x ↦ reduction j x
  isRingHom :=
    { zero_hom := ConcreteCategory.hom_ext _ _ (fun _ ↦ (reduction j).map_zero)
      one_hom := ConcreteCategory.hom_ext _ _ (fun _ ↦ (reduction j).map_one)
      add_hom := ConcreteCategory.hom_ext _ _ (fun ab ↦ (reduction j).map_add ab.1 ab.2)
      mul_hom := ConcreteCategory.hom_ext _ _ (fun ab ↦ (reduction j).map_mul ab.1 ab.2) }

private def values (alt i : Bool) : Fin 2 → Z :=
  if i then (if alt then ![104, 24] else ![72, 24]) else ![40, 536]

private theorem vanishing (alt i : Bool) (a b c d : Fin 2) :
    values alt i a * values alt i b * values alt i c * values alt i d = 0 := by
  have h : ∀ (alt i : Bool) (a b c d : Fin 2),
      values alt i a * values alt i b * values alt i c * values alt i d = 0 := by decide
  exact h alt i a b c d

private def entry (alt : Bool) (c : Fin 2) : T ⟶ P := ↾fun _ i ↦ values alt i c

private theorem words (alt : Bool) (word : Fin 4 → Fin 2) : (∏ j, entry alt (word j)) = 0 := by
  apply ConcreteCategory.hom_ext
  intro _
  rw [Fin.prod_univ_four]
  funext i
  exact vanishing alt i (word 0) (word 1) (word 2) (word 3)

private def point (alt : Bool) : T ⟶ D P := lift P 3 2 (entry alt) (words alt)

private def factorEntry (alt i : Bool) (c : Fin 2) : T ⟶ Z := ↾fun _ ↦ values alt i c
private theorem factorWords (alt i : Bool) (word : Fin 4 → Fin 2) :
    (∏ j, factorEntry alt i (word j)) = 0 := by
  apply ConcreteCategory.hom_ext
  intro _
  rw [Fin.prod_univ_four]
  exact vanishing alt i (word 0) (word 1) (word 2) (word 3)

private def factorPoint (alt i : Bool) : T ⟶ D Z :=
  lift Z 3 2 (factorEntry alt i) (factorWords alt i)

private abbrev legs (j : J) := p (choose j) ≫ ringMap j
private abbrev sourceIso : D P ≅ ∏ᶜ Sources := indexedProductRingIso 3 2 p hp
private abbrev targetIso : D Q ≅ ∏ᶜ Targets := indexedProductRingIso 3 2 q hq
private abbrev carrierMap := indexedRingFactorMap id legs q hq
private def output : T ⟶ D Q := point false ≫ map 3 2 carrierMap

-- Compute each occurrence through the native carrier lift and the old coordinate formula.
private theorem carrierRead (alt : Bool) (j : J) (c : Fin 2) :
    (point alt ≫ map 3 2 carrierMap ≫ coord Q 3 2 c ≫ (q j).hom) PUnit.unit =
      reduction j (values alt false c) := by
  rw [map_coord_assoc, point, lift_coord_assoc]
  change (entry alt c ≫ Fan.IsLimit.lift hq (fun j ↦ (legs j).hom) ≫
    (Fan.mk (Q : Type) (fun j ↦ (q j).hom)).proj j) PUnit.unit = _
  rw [Fan.IsLimit.fac]
  rfl

private theorem sameOutput (alt : Bool) : point alt ≫ map 3 2 carrierMap = output := by
  apply higherInfinitesimalsTuple.hom_ext Q 3 2
  intro c
  apply ConcreteCategory.hom_ext
  intro t
  cases t
  funext j
  change (point alt ≫ map 3 2 carrierMap ≫ coord Q 3 2 c ≫ (q j).hom) PUnit.unit =
    (point false ≫ map 3 2 carrierMap ≫ coord Q 3 2 c ≫ (q j).hom) PUnit.unit
  rw [carrierRead, carrierRead]
  rfl

private def fiberPoint (alt : Bool) :
    { x : T ⟶ D P // x ≫ map 3 2 carrierMap = output } := ⟨point alt, sameOutput alt⟩

private abbrev comparison := selectedCarrierTupleFiberEquiv
  choose ringMap 3 2 p q hp hq output

private theorem forwardRead (alt i : Bool) (c : Fin 2) :
    ((comparison (fiberPoint alt) i).val ≫ coord Z 3 2 c) PUnit.unit = values alt i c := by
  change (((point alt ≫ sourceIso.hom) ≫ Pi.π Sources i) ≫ coord Z 3 2 c) PUnit.unit = _
  simp only [Category.assoc, indexedProductRingIso_hom_π_assoc]
  rw [map_coord 3 2 (p i) c, point, lift_coord_assoc]
  rfl

-- Supply the product family directly, including the freely chosen omitted tuple.
private def chosenFamily (alt : Bool) (i : Bool) :
    selectedFactorJointFiber (T := T) (R := fun _ : Bool ↦ CommRingObjCat.mk Z)
      (S := fun j ↦ CommRingObjCat.mk (TargetRing j))
      choose ringMap 3 2 (output ≫ targetIso.hom) i := by
  refine ⟨factorPoint alt i, ?_⟩
  rintro ⟨j, hj⟩
  subst i
  simp only [cast_eq, Category.assoc, indexedProductRingIso_hom_π]
  apply higherInfinitesimalsTuple.hom_ext (TargetRing j) 3 2
  intro c
  apply ConcreteCategory.hom_ext
  intro t
  cases t
  simp only [Category.assoc]
  rw [map_coord 3 2 (ringMap j) c, map_coord 3 2 (q j) c,
    factorPoint, lift_coord_assoc]
  change reduction j (values alt false c) =
    (point false ≫ map 3 2 carrierMap ≫ coord Q 3 2 c ≫ (q j).hom) PUnit.unit
  rw [carrierRead]
  rfl

private theorem inverseRead (alt i : Bool) (c : Fin 2) :
    (((comparison.symm (chosenFamily alt)).val ≫ coord P 3 2 c) PUnit.unit) i =
      values alt i c := by
  change ((Pi.lift (fun i ↦ factorPoint alt i) ≫ sourceIso.inv) ≫
    coord P 3 2 c ≫ (p i).hom) PUnit.unit = _
  rw [Category.assoc, indexedProductRingIso_inv_coord_proj, Pi.lift_comp_π_assoc,
    factorPoint, lift_coord]
  rfl

example : ((comparison (fiberPoint false) false).val ≫ coord Z 3 2 0) PUnit.unit = 40 ∧
    ((comparison (fiberPoint false) true).val ≫ coord Z 3 2 0) PUnit.unit = 72 ∧
    ((comparison (fiberPoint true) true).val ≫ coord Z 3 2 0) PUnit.unit = 104 := by
  exact ⟨(forwardRead false false 0).trans (by decide),
    (forwardRead false true 0).trans (by decide), (forwardRead true true 0).trans (by decide)⟩

example : (((comparison.symm (chosenFamily false)).val ≫ coord P 3 2 0) PUnit.unit) true = 72 ∧
    (((comparison.symm (chosenFamily true)).val ≫ coord P 3 2 0) PUnit.unit) true = 104 := by
  exact ⟨(inverseRead false true 0).trans (by decide),
    (inverseRead true true 0).trans (by decide)⟩

example : comparison.symm (chosenFamily false) ≠ comparison.symm (chosenFamily true) := by
  intro h
  have hread := congrArg (fun x : { x : T ⟶ D P // x ≫ map 3 2 carrierMap = output } ↦
    ((x.val ≫ coord P 3 2 0) PUnit.unit) true) h
  change (((comparison.symm (chosenFamily false)).val ≫ coord P 3 2 0) PUnit.unit) true =
    (((comparison.symm (chosenFamily true)).val ≫ coord P 3 2 0) PUnit.unit) true at hread
  rw [inverseRead, inverseRead] at hread
  exact (by decide : values false true 0 ≠ values true true 0) hread

example : (output ≫ coord Q 3 2 0 ≫ (q 0).hom) PUnit.unit *
    (output ≫ coord Q 3 2 1 ≫ (q 0).hom) PUnit.unit = 448 ∧
    (output ≫ coord Q 3 2 0 ≫ (q 1).hom) PUnit.unit *
    (output ≫ coord Q 3 2 1 ≫ (q 1).hom) PUnit.unit = 64 := by
  have read (j : J) (c : Fin 2) :
      (output ≫ coord Q 3 2 c ≫ (q j).hom) PUnit.unit = reduction j (values false false c) := by
    simpa only [output, Category.assoc] using carrierRead false j c
  rw [read 0 0, read 0 1, read 1 0, read 1 1]
  decide

private abbrev E := Fin 0 → Z
private abbrev noChoice : Fin 0 → Bool := isEmptyElim
private abbrev qEmpty (j : Fin 0) := project (fun _ : Fin 0 ↦ Z) j
private abbrev hEmpty : IsLimit (Fan.mk (E : Type) fun j ↦ (qEmpty j).hom) :=
  (Types.productLimitCone (fun _ : Fin 0 ↦ Z)).isLimit
private abbrev noMap (j : Fin 0) : CommRingObjCat.mk Z ⟶ CommRingObjCat.mk Z := isEmptyElim j
private abbrev emptyCarrierMap :=
  indexedRingFactorMap id (fun j ↦ p (noChoice j) ≫ noMap j) qEmpty hEmpty
private def emptyOutput : T ⟶ D E := point false ≫ map 3 2 emptyCarrierMap
private abbrev emptyComparison :=
  selectedCarrierTupleFiberEquiv noChoice noMap 3 2 p qEmpty hp hEmpty emptyOutput

-- With no target factors the inverse still has to assemble all the input coordinates.
private def freeFamily (i : Bool) : selectedFactorJointFiber (T := T)
    (R := fun _ : Bool ↦ CommRingObjCat.mk Z) (S := fun _ : Fin 0 ↦ CommRingObjCat.mk Z)
    noChoice noMap 3 2 (emptyOutput ≫ (indexedProductRingIso 3 2 qEmpty hEmpty).hom) i :=
  ⟨factorPoint true i, fun occurrence ↦ isEmptyElim occurrence.val⟩

example : (((emptyComparison.symm freeFamily).val ≫ coord P 3 2 0) PUnit.unit) true = 104 := by
  change ((Pi.lift (fun i ↦ factorPoint true i) ≫ sourceIso.inv) ≫
    coord P 3 2 0 ≫ (p true).hom) PUnit.unit = _
  rw [Category.assoc, indexedProductRingIso_inv_coord_proj, Pi.lift_comp_π_assoc,
    factorPoint, lift_coord]
  rfl

end HigherTupleIndexedProductFiberTests
