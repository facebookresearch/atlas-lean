/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTuplePullbackRing
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.Data.ZMod.Basic

/-!
# Order-two tuples over a pullback of quotient rings

The tuples `(4,8)` over `ZMod 32` and `(12,0)` over `ZMod 24` have common image `(4,0)`
over `ZMod 8`. Their cubic words vanish; the first coordinate in the left factor has
nonzero square. The forward and inverse comparisons are tested on independently constructed
points.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory
open scoped CommRingObj RingObj

namespace HigherTuplePullbackRingTest

open higherInfinitesimalsTuple (coord pullbackRingIso map_coord pullbackRingIso_hom_fst_assoc
  pullbackRingIso_hom_snd_assoc pullbackRingIso_inv_map_fst_assoc pullbackRingIso_inv_map_snd_assoc)

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev Left := ZMod 32
private abbrev Right := ZMod 24
private abbrev Base := ZMod 8
private abbrev T := 𝟙_ Type
private abbrev L (A : Type) [CommRing A] := higherInfinitesimalsTuple A 2 2

private abbrev leftQuotient : Left →+* Base := ZMod.castHom (by decide : 8 ∣ 32) Base
private abbrev rightQuotient : Right →+* Base := ZMod.castHom (by decide : 8 ∣ 24) Base

private def asInternal {A B : Type} [CommRing A] [CommRing B] (m : A →+* B) :
    CommRingObjCat.mk A ⟶ CommRingObjCat.mk B where
  hom := ↾fun x ↦ m x
  isRingHom :=
    { zero_hom := ConcreteCategory.hom_ext _ _ (fun _ ↦ m.map_zero)
      one_hom := ConcreteCategory.hom_ext _ _ (fun _ ↦ m.map_one)
      add_hom := ConcreteCategory.hom_ext _ _ (fun pair ↦ m.map_add pair.1 pair.2)
      mul_hom := ConcreteCategory.hom_ext _ _ (fun pair ↦ m.map_mul pair.1 pair.2) }

private abbrev f := asInternal leftQuotient
private abbrev g := asInternal rightQuotient
private abbrev ringCone := CommRingCat.pullbackCone
  (CommRingCat.ofHom leftQuotient) (CommRingCat.ofHom rightQuotient)
private abbrev Carrier : Type := ringCone.pt
private abbrev p := asInternal ringCone.fst.hom
private abbrev q := asInternal ringCone.snd.hom

private theorem carrierCondition : p.hom ≫ f.hom = q.hom ≫ g.hom :=
  ConcreteCategory.hom_ext _ _ fun a ↦ a.2

private theorem carrierPullback : IsPullback p.hom q.hom f.hom g.hom := by
  apply IsPullback.of_isLimit' ⟨carrierCondition⟩
  exact (Types.pullbackLimitCone f.hom g.hom).isLimit

private abbrev leftMap := higherInfinitesimalsTuple.map 2 2 f
private abbrev rightMap := higherInfinitesimalsTuple.map 2 2 g
private abbrev Q := pullback leftMap rightMap
private abbrev comparison : L Carrier ≅ Q := pullbackRingIso 2 2 carrierPullback

example : ¬ Function.Injective leftQuotient ∧ ¬ Function.Injective rightQuotient := by
  constructor
  · intro mono
    exact (by decide : (8 : Left) ≠ 0) (mono (by decide : leftQuotient 8 = leftQuotient 0))
  · intro mono
    exact (by decide : (8 : Right) ≠ 0) (mono (by decide : rightQuotient 8 = rightQuotient 0))

private def leftValue (i : Fin 2) : Left := if i = 0 then 4 else 8
private def rightValue (i : Fin 2) : Right := if i = 0 then 12 else 0
private def commonValue (i : Fin 2) : Base := if i = 0 then 4 else 0

private theorem valueCondition (i : Fin 2) :
    leftQuotient (leftValue i) = rightQuotient (rightValue i) :=
  (by decide : ∀ j : Fin 2, leftQuotient (leftValue j) = rightQuotient (rightValue j)) i

private theorem leftCubic : ∀ a b c : Fin 2, leftValue a * leftValue b * leftValue c = 0 := by
  decide

private theorem rightCubic : ∀ a b c : Fin 2, rightValue a * rightValue b * rightValue c = 0 := by
  decide

private def carrierValue (i : Fin 2) : Carrier := ⟨(leftValue i, rightValue i), valueCondition i⟩

private def point {A : Type} [CommRing A] (value : Fin 2 → A)
    (cubic : ∀ a b c : Fin 2, value a * value b * value c = 0) : T ⟶ L A :=
  higherInfinitesimalsTuple.lift A 2 2 (fun i ↦ ↾fun _ ↦ value i) (by
    intro word
    apply ConcreteCategory.hom_ext
    intro stage
    rw [Fin.prod_univ_three]
    exact cubic (word 0) (word 1) (word 2))

private theorem point_coord {A : Type} [CommRing A] (value : Fin 2 → A)
    (cubic : ∀ a b c : Fin 2, value a * value b * value c = 0) (i : Fin 2) :
    (point value cubic ≫ coord A 2 2 i) PUnit.unit = value i :=
  ConcreteCategory.congr_hom (higherInfinitesimalsTuple.lift_coord A 2 2 _ _ i) PUnit.unit

private abbrev carrierPoint := point carrierValue (fun a b c ↦
  Subtype.ext (Prod.ext (leftCubic a b c) (rightCubic a b c)))
private abbrev leftPoint := point leftValue leftCubic
private abbrev rightPoint := point rightValue rightCubic

private theorem compatiblePoints : leftPoint ≫ leftMap = rightPoint ≫ rightMap := by
  apply higherInfinitesimalsTuple.hom_ext Base 2 2
  intro i
  apply ConcreteCategory.hom_ext
  intro stage
  cases stage
  have hl : leftMap ≫ coord Base 2 2 i = coord Left 2 2 i ≫ f.hom := map_coord 2 2 f i
  have hr : rightMap ≫ coord Base 2 2 i = coord Right 2 2 i ≫ g.hom := map_coord 2 2 g i
  simp only [Category.assoc, hl, hr]
  change leftQuotient ((leftPoint ≫ coord Left 2 2 i) PUnit.unit) =
    rightQuotient ((rightPoint ≫ coord Right 2 2 i) PUnit.unit)
  rw [point_coord, point_coord]
  exact valueCondition i

private abbrev pairPoint : T ⟶ Q := pullback.lift leftPoint rightPoint compatiblePoints

private theorem forwardLeft (i : Fin 2) :
    (carrierPoint ≫ comparison.hom ≫ pullback.fst leftMap rightMap ≫
      coord Left 2 2 i) PUnit.unit = leftValue i := by
  have h := (pullbackRingIso_hom_fst_assoc 2 2 carrierPullback (coord Left 2 2 i)).trans
    (map_coord 2 2 p i)
  rw [h]
  exact congrArg Prod.fst (congrArg Subtype.val (point_coord carrierValue _ i))

private theorem forwardRight (i : Fin 2) :
    (carrierPoint ≫ comparison.hom ≫ pullback.snd leftMap rightMap ≫
      coord Right 2 2 i) PUnit.unit = rightValue i := by
  have h := (pullbackRingIso_hom_snd_assoc 2 2 carrierPullback (coord Right 2 2 i)).trans
    (map_coord 2 2 q i)
  rw [h]
  exact congrArg Prod.snd (congrArg Subtype.val (point_coord carrierValue _ i))

private theorem inverseLeft (i : Fin 2) :
    (pairPoint ≫ comparison.inv ≫ coord Carrier 2 2 i ≫ p.hom) PUnit.unit = leftValue i := by
  have h : comparison.inv ≫ coord Carrier 2 2 i ≫ p.hom =
      pullback.fst leftMap rightMap ≫ coord Left 2 2 i :=
    ((Category.assoc _ _ _).symm.trans
      (congrArg (fun m ↦ comparison.inv ≫ m) (map_coord 2 2 p i).symm)).trans
        (pullbackRingIso_inv_map_fst_assoc 2 2 carrierPullback _)
  rw [h, pullback.lift_fst_assoc]
  exact point_coord leftValue leftCubic i

private theorem inverseRight (i : Fin 2) :
    (pairPoint ≫ comparison.inv ≫ coord Carrier 2 2 i ≫ q.hom) PUnit.unit = rightValue i := by
  have h : comparison.inv ≫ coord Carrier 2 2 i ≫ q.hom =
      pullback.snd leftMap rightMap ≫ coord Right 2 2 i :=
    ((Category.assoc _ _ _).symm.trans
      (congrArg (fun m ↦ comparison.inv ≫ m) (map_coord 2 2 q i).symm)).trans
        (pullbackRingIso_inv_map_snd_assoc 2 2 carrierPullback _)
  rw [h, pullback.lift_snd_assoc]
  exact point_coord rightValue rightCubic i

example : ((carrierPoint ≫ comparison.hom ≫ pullback.fst leftMap rightMap ≫
    coord Left 2 2 0) PUnit.unit) ^ 2 ≠ 0 := by
  rw [forwardLeft]
  decide

example (i : Fin 2) :
    (carrierPoint ≫ comparison.hom ≫ pullback.snd leftMap rightMap ≫
      coord Right 2 2 i) PUnit.unit = rightValue i := forwardRight i

example (i : Fin 2) :
    (((pairPoint ≫ comparison.inv ≫ coord Carrier 2 2 i) PUnit.unit : Carrier).val) =
      (leftValue i, rightValue i) := Prod.ext (inverseLeft i) (inverseRight i)

example (i : Fin 2) : (pairPoint ≫ pullback.fst leftMap rightMap ≫ leftMap ≫
    coord Base 2 2 i) PUnit.unit = commonValue i := by
  rw [pullback.lift_fst_assoc]
  have h : leftMap ≫ coord Base 2 2 i = coord Left 2 2 i ≫ f.hom := map_coord 2 2 f i
  rw [h]
  change leftQuotient ((leftPoint ≫ coord Left 2 2 i) PUnit.unit) = commonValue i
  rw [point_coord]
  exact (by decide : ∀ j : Fin 2, leftQuotient (leftValue j) = commonValue j) i

example : commonValue 0 ≠ 0 := by decide

example : (carrierPoint ≫ comparison.hom) ≫ comparison.inv = carrierPoint := by
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]

example : (pairPoint ≫ comparison.inv) ≫ comparison.hom = pairPoint := by
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]

end HigherTuplePullbackRingTest
