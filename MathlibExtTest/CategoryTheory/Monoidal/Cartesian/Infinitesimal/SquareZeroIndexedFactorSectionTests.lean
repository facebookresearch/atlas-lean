/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroIndexedFactorSection
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Algebra.Ring.Pi
import Mathlib.Data.ZMod.Basic

/-!
# Complementary and repeated observations modulo sixteen

Two projections of the same pair can prescribe different values, but two copies of
its first projection cannot. The second source label is unused by both selectors.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory firstOrderInfinitesimals
open scoped AddMonObj RingObj

namespace SquareZeroIndexedFactorSectionTests

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev A := ZMod 16
private abbrev F := A × A
private abbrev Labels := Fin 2
private abbrev R (_ : Labels) := F
private abbrev S (_ : Labels) := A
private abbrev P := (i : Labels) → R i
private abbrev Q := (j : Labels) → S j
private abbrev D (U : Type) [CommRing U] := firstOrderInfinitesimals (C := Type) U
private def sel (_ : Labels) : Labels := 0

private abbrev proj {V : Labels → Type} (i : Labels) : ((k : Labels) → V k) ⟶ V i :=
  ↾fun x ↦ x i

private instance {V : Labels → Type} [∀ i, CommRing (V i)] (i : Labels) :
    IsRingHom (proj (V := V) i) where
  zero_hom := rfl
  one_hom := rfl
  add_hom := rfl
  mul_hom := rfl

private def productLimit (V : Labels → Type) :
    IsLimit (Fan.mk ((i : Labels) → V i) (proj (V := V))) :=
  Fan.IsLimit.mk _ (fun s ↦ ↾fun x i ↦ s.proj i x) (fun _ _ ↦ rfl) (fun _ _ h ↦ by
    apply ConcreteCategory.hom_ext
    intro x
    funext i
    exact ConcreteCategory.congr_hom (h i) x)

private def observation (complementary : Bool) (j : Labels) : F →+* A :=
  if complementary = true ∧ j = 1 then RingHom.snd A A else RingHom.fst A A

private abbrev observe (complementary : Bool) (j : Labels) : F ⟶ A :=
  ↾observation complementary j

private instance (complementary : Bool) (j : Labels) : IsRingHom (observe complementary j) where
  zero_hom := ConcreteCategory.hom_ext _ _ fun _ ↦ map_zero (observation complementary j)
  one_hom := ConcreteCategory.hom_ext _ _ fun _ ↦ map_one (observation complementary j)
  add_hom := ConcreteCategory.hom_ext _ _ fun x ↦ map_add (observation complementary j) x.1 x.2
  mul_hom := ConcreteCategory.hom_ext _ _ fun x ↦ map_mul (observation complementary j) x.1 x.2

private abbrev actualMap (complementary : Bool) : D P ⟶ D Q :=
  indexedDiskFactorMorphism sel (proj (V := R)) (proj (V := S))
    (observe complementary) (productLimit S)

private theorem readMap (complementary : Bool) (x : D P) (j : Labels) :
    ι Q (actualMap complementary x) j = observe complementary j (ι P x (sel j)) := by
  have h := indexedDiskReindex_ι_proj (id : Labels → Labels)
    (fun j ↦ proj (V := R) (sel j) ≫ observe complementary j)
    (proj (V := S)) (productLimit S) j
  exact ConcreteCategory.congr_hom h x

private def rawSection (y : D Q) (i : Labels) : F :=
  if i = 0 then (ι Q y 0, ι Q y 1) else (0, 0)

private def actualSection : D Q ⟶ D P := lift (↾rawSection) (by
  apply ConcreteCategory.hom_ext
  intro y
  have h : ι Q y * ι Q y = 0 := ConcreteCategory.congr_hom (ι_mul_ι Q) y
  change rawSection y * rawSection y = 0
  funext i
  change rawSection y i * rawSection y i = 0
  by_cases hi : i = 0
  · simp only [rawSection, ite_eq_left hi]
    exact Prod.ext (congrFun h 0) (congrFun h 1)
  · simp only [rawSection, ite_eq_right hi]
    exact Prod.ext (zero_mul _) (zero_mul _))

private theorem readSection (y : D Q) : ι P (actualSection y) = rawSection y := by
  have h : actualSection ≫ ι P = (↾rawSection) := by
    unfold actualSection
    exact lift_ι _ _
  exact ConcreteCategory.congr_hom h y

private theorem sectionEquation : actualSection ≫ actualMap true = 𝟙 (D Q) := by
  apply firstOrderInfinitesimals.hom_ext
  apply ConcreteCategory.hom_ext
  intro y
  funext j
  change ι Q (actualMap true (actualSection y)) j = ι Q y j
  rw [readMap, readSection]
  fin_cases j <;> rfl

private def targetValues (j : Labels) : A := if j = 0 then 4 else 12
private theorem targetSq : ∀ j, targetValues j * targetValues j = 0 := by decide
private def target : PUnit ⟶ D Q :=
  lift (↾fun _ ↦ targetValues) (ConcreteCategory.hom_ext _ _ (fun _ ↦ funext targetSq))
private abbrev y := target PUnit.unit

private theorem readTarget : ι Q y = targetValues := by
  have h : target ≫ ι Q = (↾fun _ ↦ targetValues) := by
    unfold target
    exact lift_ι _ _
  exact ConcreteCategory.congr_hom h PUnit.unit

/-- The explicit section assembles both prescribed values and fills the unused label with zero. -/
example : ι P (actualSection y) 0 = (4, 12) ∧ ι P (actualSection y) 1 = (0, 0) ∧
    ι Q (actualMap true (actualSection y)) 0 = 4 ∧
    ι Q (actualMap true (actualSection y)) 1 = 12 := by
  simp only [readMap, readSection, rawSection, readTarget]
  exact ⟨rfl, rfl, rfl, rfl⟩

private def separate (j : Labels) : PUnit ⟶ D F :=
  lift (↾fun _ : PUnit ↦ ((targetValues j, 0) : F)) (by
    apply ConcreteCategory.hom_ext
    intro x
    change ((targetValues j, 0) : F) * (targetValues j, 0) = 0
    exact Prod.ext (targetSq j) (zero_mul _))

private theorem separateReading (j : Labels) :
    ι A (map (observe false j) (separate j PUnit.unit)) = targetValues j := by
  have h : separate j ≫ ι F = (↾fun _ ↦ (targetValues j, 0)) := by
    unfold separate
    exact lift_ι _ _
  have hmap := ConcreteCategory.congr_hom (map_ι (observe false j)) (separate j PUnit.unit)
  change ι A (map (observe false j) (separate j PUnit.unit)) =
    observe false j (ι F (separate j PUnit.unit)) at hmap
  have hpoint := ConcreteCategory.congr_hom h PUnit.unit
  change ι F (separate j PUnit.unit) = (targetValues j, 0) at hpoint
  rw [hmap, hpoint]
  rfl

/-- The actual repeated observations lift separately but cannot attain this target together. -/
example : (∀ j : Labels, ∃ x : D F, map (observe false j) x = map (proj (V := S) j) y) ∧
    ¬ ∃ x : D P, actualMap false x = y := by
  refine ⟨?_, ?_⟩
  · intro j
    refine ⟨separate j PUnit.unit, (mono_iff_injective (ι A)).mp inferInstance ?_⟩
    have selected := ConcreteCategory.congr_hom (map_ι (proj (V := S) j)) y
    change ι A (map (proj (V := S) j) y) = ι Q y j at selected
    exact (separateReading j).trans ((congrFun readTarget j).symm.trans selected.symm)
  · rintro ⟨x, hx⟩
    have a := readMap false x 0
    have b := readMap false x 1
    rw [hx, readTarget] at a b
    exact (by decide : (4 : A) ≠ 12) (a.trans b.symm)

example : IsSplitEpi (indexedDiskJointMap (R := R) (S := S) sel (observe true) 0) :=
  (isSplitEpi_indexedDiskFactorMorphism_iff (R := R) (S := S) sel (observe true)
    (proj (V := R)) (proj (V := S)) (productLimit R) (productLimit S)).mp
      (IsSplitEpi.mk' ⟨actualSection, sectionEquation⟩) 0 ⟨0, rfl⟩

private abbrev Occurrence := {j : Labels // sel j = 0}
private abbrev Obs (_ : Occurrence) := D A
private abbrev firstOccurrence : Occurrence := ⟨0, rfl⟩
private abbrev secondOccurrence : Occurrence := ⟨1, rfl⟩

private def occurrenceValue (o : Occurrence) : A := if o.val = 0 then 4 else 12

private theorem occurrenceSq (o : Occurrence) : occurrenceValue o * occurrenceValue o = 0 := by
  by_cases h : o.val = 0
  · simpa only [occurrenceValue, ite_eq_left h] using (by decide : (4 : A) * 4 = 0)
  · simpa only [occurrenceValue, ite_eq_right h] using (by decide : (12 : A) * 12 = 0)

private def occurrencePoint (o : Occurrence) : PUnit ⟶ Obs o :=
  lift (↾fun _ ↦ occurrenceValue o) (ConcreteCategory.hom_ext _ _ (fun _ ↦ occurrenceSq o))

private abbrev occurrenceTarget := Pi.lift occurrencePoint
private abbrev repeatedJoint : D F ⟶ ∏ᶜ Obs :=
  indexedDiskJointMap (R := R) (S := S) sel (observe false) 0

private theorem readOccurrenceTarget (o : Occurrence) :
    ι A (Pi.π Obs o (occurrenceTarget PUnit.unit)) = occurrenceValue o := by
  have h : occurrencePoint o ≫ ι A = (↾fun _ ↦ occurrenceValue o) := by
    unfold occurrencePoint
    exact lift_ι _ _
  exact ConcreteCategory.congr_hom
    ((congrArg (· ≫ ι A) (Pi.lift_comp_π occurrencePoint o)).trans h) PUnit.unit

private theorem readRepeatedJoint (x : D F) (o : Occurrence) :
    ι A (Pi.π Obs o (repeatedJoint x)) = (ι F x).1 := by
  have h : repeatedJoint ≫ Pi.π Obs o = map (observe false o.val) := by
    change indexedDiskJointMap (R := R) (S := S) sel (observe false) 0 ≫
      Pi.π Obs o = map (observe false o.val)
    rw [indexedDiskJointMap, Pi.lift_comp_π]
    exact Category.id_comp _
  exact ConcreteCategory.congr_hom
    ((congrArg (· ≫ ι A) h).trans (map_ι (observe false o.val))) x

/-- The two actual coordinates of the occurrence product cannot have a common preimage. -/
example : ι A (Pi.π Obs firstOccurrence (occurrenceTarget PUnit.unit)) = 4 ∧
    ι A (Pi.π Obs secondOccurrence (occurrenceTarget PUnit.unit)) = 12 ∧
    ¬ ∃ x : D F, repeatedJoint x = occurrenceTarget PUnit.unit := by
  have firstRead : ι A (Pi.π Obs firstOccurrence (occurrenceTarget PUnit.unit)) = 4 :=
    readOccurrenceTarget firstOccurrence
  have secondRead : ι A (Pi.π Obs secondOccurrence (occurrenceTarget PUnit.unit)) = 12 :=
    readOccurrenceTarget secondOccurrence
  refine ⟨firstRead, secondRead, ?_⟩
  rintro ⟨x, hx⟩
  have firstCoord := readRepeatedJoint x firstOccurrence
  have secondCoord := readRepeatedJoint x secondOccurrence
  rw [hx, firstRead] at firstCoord
  rw [hx, secondRead] at secondCoord
  exact (by decide : (4 : A) ≠ 12) (firstCoord.trans secondCoord.symm)

end SquareZeroIndexedFactorSectionTests
