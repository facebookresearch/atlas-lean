/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleIndexedProductFiber
import all MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleFiberStage
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Data.ZMod.Basic

/-!
Nonconstant Boolean-stage tuples pass through the native product and carrier
comparisons. Swapping stages changes the readbacks, including in an omitted
factor whose tuple is freely supplied.
-/


noncomputable section

open CategoryTheory Limits MonoidalCategory higherInfinitesimalsTuple
open scoped RingObj CommRingObj

namespace HigherTupleFiberStageTests

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev J := Fin 2
private abbrev Z := ZMod 1024
private def modulus : J → ℕ := ![512, 128]
private abbrev TargetRing (j : J) := ZMod (modulus j)
private abbrev P := Bool → Z
private abbrev Q := ∀ j, TargetRing j
private abbrev T := Bool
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

private def stageSwap : T ⟶ T := ↾Bool.not
private def values (swapped alt i t : Bool) : Fin 2 → Z :=
  if i then
    if swapped != t then (if alt then ![120, 40] else ![88, 24])
    else (if alt then ![104, 24] else ![72, 24])
  else if swapped != t then ![24, 504] else ![40, 536]

private theorem vanishing : ∀ (swapped alt i t : Bool) (a b c d : Fin 2),
    values swapped alt i t a * values swapped alt i t b *
      values swapped alt i t c * values swapped alt i t d = 0 := by decide

private def entry (swapped alt : Bool) (c : Fin 2) : T ⟶ P :=
  ↾fun t i ↦ values swapped alt i t c
private theorem words (swapped alt : Bool) (word : Fin 4 → Fin 2) :
    (∏ j, entry swapped alt (word j)) = 0 := by
  apply ConcreteCategory.hom_ext
  intro t
  rw [Fin.prod_univ_four]
  funext i
  exact vanishing swapped alt i t (word 0) (word 1) (word 2) (word 3)

private def point (swapped alt : Bool) : T ⟶ D P :=
  lift P 3 2 (entry swapped alt) (words swapped alt)

private def factorEntry (swapped alt i : Bool) (c : Fin 2) : T ⟶ Z :=
  ↾fun t ↦ values swapped alt i t c
private theorem factorWords (swapped alt i : Bool) (word : Fin 4 → Fin 2) :
    (∏ j, factorEntry swapped alt i (word j)) = 0 := by
  apply ConcreteCategory.hom_ext
  intro t
  rw [Fin.prod_univ_four]
  exact vanishing swapped alt i t (word 0) (word 1) (word 2) (word 3)

private def factorPoint (swapped alt i : Bool) : T ⟶ D Z :=
  lift Z 3 2 (factorEntry swapped alt i) (factorWords swapped alt i)

private abbrev legs (j : J) := p (choose j) ≫ ringMap j
private abbrev sourceIso : D P ≅ ∏ᶜ Sources := indexedProductRingIso 3 2 p hp
private abbrev targetIso : D Q ≅ ∏ᶜ Targets := indexedProductRingIso 3 2 q hq
private abbrev carrierMap := indexedRingFactorMap id legs q hq
private def output (swapped : Bool) : T ⟶ D Q := point swapped false ≫ map 3 2 carrierMap
private abbrev target (swapped : Bool) := output swapped ≫ targetIso.hom

private theorem carrierRead (swapped alt t : Bool) (j : J) (c : Fin 2) :
    (point swapped alt ≫ map 3 2 carrierMap ≫ coord Q 3 2 c ≫ (q j).hom) t =
      reduction j (values swapped alt false t c) := by
  rw [map_coord_assoc, point, lift_coord_assoc]
  change (entry swapped alt c ≫ Fan.IsLimit.lift hq (fun j ↦ (legs j).hom) ≫
    (Fan.mk (Q : Type) (fun j ↦ (q j).hom)).proj j) t = _
  rw [Fan.IsLimit.fac]
  rfl

private theorem sameOutput (swapped alt : Bool) :
    point swapped alt ≫ map 3 2 carrierMap = output swapped := by
  apply higherInfinitesimalsTuple.hom_ext Q 3 2
  intro c
  apply ConcreteCategory.hom_ext
  intro t
  funext j
  change (point swapped alt ≫ map 3 2 carrierMap ≫ coord Q 3 2 c ≫ (q j).hom) t =
    (point swapped false ≫ map 3 2 carrierMap ≫ coord Q 3 2 c ≫ (q j).hom) t
  rw [carrierRead, carrierRead]
  rfl

private def carrierPoint (swapped alt : Bool) :
    {x : T ⟶ D P // x ≫ map 3 2 carrierMap = output swapped} :=
  ⟨point swapped alt, sameOutput swapped alt⟩

private abbrev carrierEquiv (swapped : Bool) :=
  selectedCarrierTupleFiberEquiv choose ringMap 3 2 p q hp hq (output swapped)
private abbrev piEquiv (swapped : Bool) :=
  selectedFactorProductFiberEquiv (T := T)
    (R := fun _ : Bool ↦ CommRingObjCat.mk Z)
    (S := fun j ↦ CommRingObjCat.mk (TargetRing j)) choose ringMap 3 2 (target swapped)

private def family (swapped alt i : Bool) :
    selectedFactorJointFiber (T := T) (R := fun _ : Bool ↦ CommRingObjCat.mk Z)
      (S := fun j ↦ CommRingObjCat.mk (TargetRing j)) choose ringMap 3 2 (target swapped) i := by
  refine ⟨factorPoint swapped alt i, ?_⟩
  rintro ⟨j, hj⟩
  subst i
  simp only [cast_eq, Category.assoc, indexedProductRingIso_hom_π]
  apply higherInfinitesimalsTuple.hom_ext (TargetRing j) 3 2
  intro c
  apply ConcreteCategory.hom_ext
  intro t
  simp only [Category.assoc]
  rw [map_coord 3 2 (ringMap j) c, map_coord 3 2 (q j) c, factorPoint, lift_coord_assoc]
  change reduction j (values swapped alt false t c) =
    (point swapped false ≫ map 3 2 carrierMap ≫ coord Q 3 2 c ≫ (q j).hom) t
  rw [carrierRead]
  rfl

private abbrev selectedMap : (∏ᶜ Sources) ⟶ ∏ᶜ Targets :=
  Pi.map' choose (fun j ↦ map 3 2 (ringMap j))
private def piPoint (swapped alt : Bool) :
    {x : T ⟶ ∏ᶜ Sources // x ≫ selectedMap = target swapped} := by
  refine ⟨Pi.lift (factorPoint swapped alt), ?_⟩
  apply Pi.hom_ext
  intro j
  rw [Category.assoc, Pi.map'_comp_π, ← Category.assoc, Pi.lift_comp_π]
  exact (family swapped alt (choose j)).property ⟨j, rfl⟩

private theorem move_target : stageSwap ≫ output false = output true := by
  have h : stageSwap ≫ point false false = point true false := by
    apply higherInfinitesimalsTuple.hom_ext P 3 2
    intro j
    rw [Category.assoc, point, lift_coord, point, lift_coord]
    apply ConcreteCategory.hom_ext
    intro t
    cases t <;> rfl
  rw [output, ← Category.assoc, h, output]

private def read (x : T ⟶ D Z) (t : Bool) (c : Fin 2) : Z := (x ≫ coord Z 3 2 c) t
private theorem forwardPi (swapped alt i t : Bool) (c : Fin 2) :
    read (piEquiv swapped (piPoint swapped alt) i).val t c = values swapped alt i t c := by
  change ((Pi.lift (factorPoint swapped alt) ≫ Pi.π Sources i) ≫ coord Z 3 2 c) t = _
  rw [Pi.lift_comp_π, factorPoint, lift_coord]
  rfl
private theorem forwardCarrier (swapped alt i t : Bool) (c : Fin 2) :
    read (carrierEquiv swapped (carrierPoint swapped alt) i).val t c =
      values swapped alt i t c := by
  change (((point swapped alt ≫ sourceIso.hom) ≫ Pi.π Sources i) ≫ coord Z 3 2 c) t = _
  simp only [Category.assoc, indexedProductRingIso_hom_π_assoc]
  rw [map_coord 3 2 (p i) c, point, lift_coord_assoc]
  rfl
private theorem inversePi (swapped alt i t : Bool) (c : Fin 2) :
    read (((piEquiv swapped).symm (family swapped alt)).val ≫ Pi.π Sources i) t c =
      values swapped alt i t c := by
  change ((Pi.lift (factorPoint swapped alt) ≫ Pi.π Sources i) ≫ coord Z 3 2 c) t = _
  rw [Pi.lift_comp_π, factorPoint, lift_coord]
  rfl
private theorem inverseCarrier (swapped alt i t : Bool) (c : Fin 2) :
    ((((carrierEquiv swapped).symm (family swapped alt)).val ≫ coord P 3 2 c) t) i =
      values swapped alt i t c := by
  change ((Pi.lift (fun i ↦ factorPoint swapped alt i) ≫ sourceIso.inv) ≫
    coord P 3 2 c ≫ (p i).hom) t = _
  rw [Category.assoc, indexedProductRingIso_inv_coord_proj, Pi.lift_comp_π_assoc,
    factorPoint, lift_coord]
  rfl

/-- Both forward comparisons retain the freely supplied, unequal omitted values after swapping. -/
example : read (piEquiv true (piPoint true false) true).val false 0 = 88 ∧
    read (carrierEquiv true (carrierPoint true true) true).val false 0 = 120 :=
  ⟨(forwardPi true false true false 0).trans (by decide),
    (forwardCarrier true true true false 0).trans (by decide)⟩

/-- The inverses assemble independently supplied omitted choices even after swapping. -/
example : read (((piEquiv true).symm (family true true)).val ≫ Pi.π Sources true) false 0 = 120 ∧
    ((((carrierEquiv true).symm (family true false)).val ≫ coord P 3 2 0) false) true = 88 :=
  ⟨(inversePi true true true false 0).trans (by decide),
    (inverseCarrier true false true false 0).trans (by decide)⟩

private def mixed (x : T ⟶ D Z) (t : Bool) : Z := read x t 0 * read x t 1
private def mixedWord (x : T ⟶ D Z) (t : Bool) : Z :=
  (read x t 0 * read x t 1) * read x t 0 * read x t 1

/-- The moved selected factor keeps a nonzero mixed quadratic but kills a mixed quartic. -/
example : mixed (carrierEquiv true (carrierPoint true false) false).val false = 832 ∧
    mixedWord (carrierEquiv true (carrierPoint true false) false).val false = 0 := by
  unfold mixed mixedWord
  rw [forwardCarrier true false false false 0, forwardCarrier true false false false 1]
  decide

example :
    mixedWord (((piEquiv true).symm (family true true)).val ≫ Pi.π Sources true) false =
      0 := by
  unfold mixedWord
  rw [inversePi true true true false 0, inversePi true true true false 1]
  decide

-- The target itself moves along the nonidentity stage map, independently of either comparison.
example : stageSwap ≫ output false = output true := move_target

private theorem move_pi_target : stageSwap ≫ target false = target true := by
  rw [← Category.assoc, move_target]

private def restrictFamily (alt i : Bool) :
    selectedFactorJointFiber (T := T) (R := fun _ : Bool ↦ CommRingObjCat.mk Z)
      (S := fun j ↦ CommRingObjCat.mk (TargetRing j)) choose ringMap 3 2 (target true) i :=
  selectedFactorJointFiberPrecomp (T := T) (U := T)
    (R := fun _ : Bool ↦ CommRingObjCat.mk Z)
    (S := fun j ↦ CommRingObjCat.mk (TargetRing j)) choose ringMap 3 2 stageSwap
    (target false) (target true) move_pi_target i (family false alt i)

private theorem restrictFamily_eq (alt : Bool) : restrictFamily alt = family true alt := by
  funext i
  apply Subtype.ext
  change stageSwap ≫ factorPoint false alt i = factorPoint true alt i
  apply higherInfinitesimalsTuple.hom_ext Z 3 2
  intro j
  have h (swapped : Bool) : factorPoint swapped alt i ≫ coord Z 3 2 j =
      factorEntry swapped alt i j := lift_coord Z 3 2 _ _ j
  rw [Category.assoc, h false, h true]
  apply ConcreteCategory.hom_ext
  intro t
  cases t <;> rfl

/-- The actual inverse on the restricted family retains the same omitted value
as precomposing the old carrier inverse, independently read from the native lift. -/
example :
    ((((carrierEquiv true).symm (restrictFamily true)).val ≫ coord P 3 2 0) false) true = 120 ∧
      (((stageSwap ≫ ((carrierEquiv false).symm (family false true)).val ≫
        coord P 3 2 0) false) true) = 120 := by
  rw [restrictFamily_eq]
  refine ⟨(inverseCarrier true true true false 0).trans (by decide), ?_⟩
  change ((((carrierEquiv false).symm (family false true)).val ≫ coord P 3 2 0) true) true = _
  exact (inverseCarrier false true true true 0).trans (by decide)

example : read (((piEquiv true).symm (restrictFamily false)).val ≫ Pi.π Sources true) false 0 = 88 ∧
    read (stageSwap ≫ ((piEquiv false).symm (family false false)).val ≫ Pi.π Sources true) false 0 =
      88 := by
  rw [restrictFamily_eq]
  refine ⟨(inversePi true false true false 0).trans (by decide), ?_⟩
  change read (((piEquiv false).symm (family false false)).val ≫ Pi.π Sources true) true 0 = _
  exact (inversePi false false true true 0).trans (by decide)

example : read (stageSwap ≫ (piEquiv false (piPoint false false) true).val) false 0 = 88 ∧
    read (stageSwap ≫ (carrierEquiv false (carrierPoint false true) true).val) false 0 = 120 := by
  constructor
  · change read (piEquiv false (piPoint false false) true).val true 0 = _
    exact (forwardPi false false true true 0).trans (by decide)
  · change read (carrierEquiv false (carrierPoint false true) true).val true 0 = _
    exact (forwardCarrier false true true true 0).trans (by decide)

private abbrev E := Fin 0 → Z
private abbrev noChoose : Fin 0 → Bool := isEmptyElim
private abbrev noMap (j : Fin 0) : CommRingObjCat.mk Z ⟶ CommRingObjCat.mk Z := isEmptyElim j
private abbrev qEmpty (j : Fin 0) := project (fun _ : Fin 0 ↦ Z) j
private abbrev hEmpty : IsLimit (Fan.mk (E : Type) fun j ↦ (qEmpty j).hom) :=
  (Types.productLimitCone (fun _ : Fin 0 ↦ Z)).isLimit
private abbrev emptyMap :=
  indexedRingFactorMap id (fun j ↦ p (noChoose j) ≫ noMap j) qEmpty hEmpty
private def emptyTarget : T ⟶ D E := stageSwap ≫ point false false ≫ map 3 2 emptyMap
private abbrev emptyEquiv :=
  selectedCarrierTupleFiberEquiv noChoose noMap 3 2 p qEmpty hp hEmpty emptyTarget
private def unrestricted (alt i : Bool) : selectedFactorJointFiber (T := T)
    (R := fun _ : Bool ↦ CommRingObjCat.mk Z) (S := fun _ : Fin 0 ↦ CommRingObjCat.mk Z)
    noChoose noMap 3 2 (emptyTarget ≫ (indexedProductRingIso 3 2 qEmpty hEmpty).hom) i :=
  ⟨factorPoint true alt i, fun j ↦ isEmptyElim j.val⟩

/-- An actual empty target does not discard either independently supplied source choice. -/
example (alt : Bool) :
    ((((emptyEquiv.symm (unrestricted alt)).val ≫ coord P 3 2 0) false) true) =
      values true alt true false 0 := by
  change ((Pi.lift (fun i ↦ factorPoint true alt i) ≫ sourceIso.inv) ≫
    coord P 3 2 0 ≫ (p true).hom) false = _
  rw [Category.assoc, indexedProductRingIso_inv_coord_proj, Pi.lift_comp_π_assoc,
    factorPoint, lift_coord]
  rfl

/-- The same actual selected word vanishes after moving the stage in the product path. -/
example : mixedWord (piEquiv true (piPoint true false) false).val false = 0 := by
  unfold mixedWord
  rw [forwardPi true false false false 0, forwardPi true false false false 1]
  decide

/-- A word read from the actual reassembled carrier also vanishes at the moved stage. -/
example :
    let x := ((carrierEquiv true).symm (family true true)).val
    ((x ≫ coord P 3 2 0) false) true * ((x ≫ coord P 3 2 1) false) true *
        ((x ≫ coord P 3 2 0) false) true * ((x ≫ coord P 3 2 1) false) true = 0 := by
  dsimp only
  rw [inverseCarrier true true true false 0, inverseCarrier true true true false 1]
  decide

end HigherTupleFiberStageTests
