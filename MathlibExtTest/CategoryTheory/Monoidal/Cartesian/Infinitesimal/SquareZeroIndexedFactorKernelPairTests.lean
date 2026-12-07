/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroIndexedFactorKernelPair
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Algebra.Ring.Pi
import Mathlib.Data.ZMod.Basic

/-!
# A repeated projection and an unused disk factor

Two occurrences of the first projection both observe the same source factor.
Neither its second coordinate nor the unused factor is constrained by the observations.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory firstOrderInfinitesimals
open scoped AddMonObj RingObj

namespace SquareZeroIndexedFactorKernelPairTests

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev A := ZMod 16
private abbrev F := A × A
private abbrev Labels := Fin 2
private abbrev R (_ : Labels) := F
private abbrev S (_ : Labels) := A
private abbrev P := Labels → F
private abbrev Q := Labels → A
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

private def carrierLimit (V : Labels → Type) :
    IsLimit (Fan.mk ((i : Labels) → V i) (proj (V := V))) :=
  Fan.IsLimit.mk _ (fun s ↦ ↾fun x i ↦ s.proj i x) (fun _ _ ↦ rfl) (fun _ _ h ↦ by
    apply ConcreteCategory.hom_ext
    intro x
    funext i
    exact ConcreteCategory.congr_hom (h i) x)

private abbrev observe (_ : Labels) : F ⟶ A := ↾RingHom.fst A A
private instance (j : Labels) : IsRingHom (observe j) where
  zero_hom := rfl
  one_hom := rfl
  add_hom := rfl
  mul_hom := rfl

private abbrev actual : D P ⟶ D Q :=
  indexedDiskFactorMorphism sel (proj (V := R)) (proj (V := S)) observe (carrierLimit S)
private abbrev joint (i : Labels) := indexedDiskJointMap (R := R) (S := S) sel observe i
private abbrev pairs (i : Labels) := pullback (joint i) (joint i)
private abbrev comparison := indexedDiskKernelPairIso (R := R) (S := S) sel observe
  (proj (V := R)) (proj (V := S)) (carrierLimit R) (carrierLimit S)

private def disk {U : Type} [CommRing U] (a : U) (h : a * a = 0) : PUnit ⟶ D U :=
  lift (↾fun _ ↦ a) (ConcreteCategory.hom_ext _ _ fun _ ↦ h)

private theorem diskCoord {U : Type} [CommRing U] (a : U) (h : a * a = 0) :
    disk a h ≫ ι U = (↾fun _ ↦ a) := lift_ι _ _

private theorem actualCoord (x : D P) (j : Labels) : ι Q (actual x) j = (ι P x 0).1 := by
  have h := indexedDiskReindex_ι_proj (id : Labels → Labels)
    (fun j ↦ proj (V := R) (sel j) ≫ observe j) (proj (V := S)) (carrierLimit S) j
  exact ConcreteCategory.congr_hom h x

private def leftValues (i : Labels) : F := if i = 0 then (4, 8) else (12, 8)
private def rightValues (i : Labels) : F := if i = 0 then (4, 12) else (8, 4)
private theorem leftSq : leftValues * leftValues = 0 := funext (by decide)
private theorem rightSq : rightValues * rightValues = 0 := funext (by decide)
private abbrev leftPoint := disk leftValues leftSq
private abbrev rightPoint := disk rightValues rightSq

private theorem equalImages : leftPoint ≫ actual = rightPoint ≫ actual := by
  apply firstOrderInfinitesimals.hom_ext
  apply ConcreteCategory.hom_ext
  intro t
  funext j
  change ι Q (actual (leftPoint t)) j = ι Q (actual (rightPoint t)) j
  rw [actualCoord, actualCoord]
  have left : ι P (leftPoint t) = leftValues :=
    ConcreteCategory.congr_hom (diskCoord leftValues leftSq) t
  have right : ι P (rightPoint t) = rightValues :=
    ConcreteCategory.congr_hom (diskCoord rightValues rightSq) t
  rw [left, right]
  rfl

private abbrev globalPair := pullback.lift leftPoint rightPoint equalImages

private theorem readForwardLeft (i : Labels) :
    ((globalPair ≫ comparison.hom ≫ Pi.π pairs i ≫ pullback.fst (joint i) (joint i) ≫ ι F)
      PUnit.unit) = leftValues i := by
  dsimp only [comparison, indexedDiskKernelPairIso]
  simp only [Category.assoc, Pi.lift_comp_π_assoc, pullback.lift_fst_assoc, map_ι,
    reassoc_of% diskCoord]
  rfl

private theorem readForwardRight (i : Labels) :
    ((globalPair ≫ comparison.hom ≫ Pi.π pairs i ≫ pullback.snd (joint i) (joint i) ≫ ι F)
      PUnit.unit) = rightValues i := by
  dsimp only [comparison, indexedDiskKernelPairIso]
  simp only [Category.assoc, Pi.lift_comp_π_assoc, pullback.lift_snd_assoc, map_ι,
    reassoc_of% diskCoord]
  rfl

/-- Restriction reads unequal pairs at both the selected and the unseen labels. -/
example :
    ((globalPair ≫ comparison.hom ≫ Pi.π pairs 0 ≫ pullback.fst (joint 0) (joint 0) ≫ ι F)
      PUnit.unit) = (4, 8) ∧
    ((globalPair ≫ comparison.hom ≫ Pi.π pairs 0 ≫ pullback.snd (joint 0) (joint 0) ≫ ι F)
      PUnit.unit) = (4, 12) ∧
    ((globalPair ≫ comparison.hom ≫ Pi.π pairs 1 ≫ pullback.fst (joint 1) (joint 1) ≫ ι F)
      PUnit.unit) = (12, 8) ∧
    ((globalPair ≫ comparison.hom ≫ Pi.π pairs 1 ≫ pullback.snd (joint 1) (joint 1) ≫ ι F)
      PUnit.unit) = (8, 4) :=
  ⟨readForwardLeft 0, readForwardRight 0, readForwardLeft 1, readForwardRight 1⟩

private def localLeft (i : Labels) : F := if i = 0 then (8, 4) else (4, 0)
private def localRight (i : Labels) : F := if i = 0 then (8, 12) else (12, 4)
private theorem localLeftSq : ∀ i, localLeft i * localLeft i = 0 := by decide
private theorem localRightSq : ∀ i, localRight i * localRight i = 0 := by decide

private theorem localCompatible (i : Labels) :
    disk (localLeft i) (localLeftSq i) ≫ joint i =
      disk (localRight i) (localRightSq i) ≫ joint i := by
  apply Pi.hom_ext
  intro j
  have hi : i = 0 := j.property.symm
  subst i
  apply firstOrderInfinitesimals.hom_ext (R := A)
  simp only [indexedDiskJointMap, Category.assoc, Pi.lift_comp_π, eqToHom_refl,
    Category.id_comp, map_ι, reassoc_of% diskCoord]
  rfl

private abbrev localPair (i : Labels) : PUnit ⟶ pairs i :=
  pullback.lift (disk (localLeft i) (localLeftSq i)) (disk (localRight i) (localRightSq i))
    (localCompatible i)
private abbrev assembled := Pi.lift localPair ≫ comparison.inv

private theorem readBackwardLeft (i : Labels) :
    (assembled ≫ pullback.fst actual actual ≫ ι P ≫ proj (V := R) i) PUnit.unit = localLeft i := by
  dsimp only [assembled, comparison, indexedDiskKernelPairIso]
  simp only [Category.assoc, pullback.lift_fst_assoc, indexedProductDiskIso_inv_ι_proj,
    Pi.lift_comp_π_assoc, pullback.lift_fst_assoc, diskCoord]
  rfl

private theorem readBackwardRight (i : Labels) :
    (assembled ≫ pullback.snd actual actual ≫ ι P ≫ proj (V := R) i) PUnit.unit = localRight i := by
  dsimp only [assembled, comparison, indexedDiskKernelPairIso]
  simp only [Category.assoc, pullback.lift_snd_assoc, indexedProductDiskIso_inv_ι_proj,
    Pi.lift_comp_π_assoc, pullback.lift_snd_assoc, diskCoord]
  rfl

/-- The inverse reads the two separately supplied families through the full carrier projections. -/
example : (assembled ≫ pullback.fst actual actual ≫ ι P ≫ proj (V := R) 0) PUnit.unit = (8, 4) ∧
    (assembled ≫ pullback.snd actual actual ≫ ι P ≫ proj (V := R) 0) PUnit.unit = (8, 12) ∧
    (assembled ≫ pullback.fst actual actual ≫ ι P ≫ proj (V := R) 1) PUnit.unit = (4, 0) ∧
    (assembled ≫ pullback.snd actual actual ≫ ι P ≫ proj (V := R) 1) PUnit.unit = (12, 4) :=
  ⟨readBackwardLeft 0, readBackwardRight 0, readBackwardLeft 1, readBackwardRight 1⟩

private def changedValues (i : Labels) : F := if i = 0 then (8, 12) else (8, 4)
private theorem changedSq : changedValues * changedValues = 0 := funext (by decide)

/-- Changing the observable coordinate prevents the two points from forming a kernel pair. -/
example : leftPoint ≫ actual ≠ disk changedValues changedSq ≫ actual := by
  intro h
  have e := congrArg (fun z : PUnit ⟶ D Q ↦ ι Q (z PUnit.unit) 0) h
  change ι Q (actual (leftPoint PUnit.unit)) 0 =
    ι Q (actual (disk changedValues changedSq PUnit.unit)) 0 at e
  rw [actualCoord, actualCoord] at e
  have l := ConcreteCategory.congr_hom (diskCoord leftValues leftSq) PUnit.unit
  have r := ConcreteCategory.congr_hom (diskCoord changedValues changedSq) PUnit.unit
  change ι P (leftPoint PUnit.unit) = leftValues at l
  change ι P (disk changedValues changedSq PUnit.unit) = changedValues at r
  rw [l, r] at e
  exact (by decide : (4 : A) ≠ 8) e

example : IsLimit (BinaryFan.mk (pullback.fst (joint 1) (joint 1))
    (pullback.snd (joint 1) (joint 1))) :=
  indexedDiskJointKernelPairIsProductOfUnused (R := R) (S := S) sel observe 1 (by decide)

end SquareZeroIndexedFactorKernelPairTests
