/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroPullbackRing
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.Data.ZMod.Basic

/-! # Square-zero coordinates in a pullback along quotient ring maps -/

noncomputable section

open CategoryTheory Limits MonoidalCategory firstOrderInfinitesimals
open scoped RingObj CommRingObj

namespace SquareZeroPullbackRingTest

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev B := ZMod 8
private abbrev R := ZMod 16
private abbrev S := ZMod 48
private abbrev D (A : Type) [CommRing A] := firstOrderInfinitesimals A
private abbrev T := 𝟙_ Type
private abbrev leftQuotient : R →+* B := ZMod.castHom (by decide : 8 ∣ 16) B
private abbrev rightQuotient : S →+* B := ZMod.castHom (by decide : 8 ∣ 48) B

private def internal {A A' : Type} [CommRing A] [CommRing A'] (f : A →+* A') : A ⟶ A' :=
  ↾fun x ↦ f x

private instance {A A' : Type} [CommRing A] [CommRing A'] (f : A →+* A') :
    IsRingHom (internal f) where
  zero_hom := ConcreteCategory.hom_ext _ _ (fun _ ↦ f.map_zero)
  one_hom := ConcreteCategory.hom_ext _ _ (fun _ ↦ f.map_one)
  add_hom := ConcreteCategory.hom_ext _ _ (fun p ↦ f.map_add p.1 p.2)
  mul_hom := ConcreteCategory.hom_ext _ _ (fun p ↦ f.map_mul p.1 p.2)

private abbrev f := internal leftQuotient
private abbrev g := internal rightQuotient
private abbrev ringCone := CommRingCat.pullbackCone
  (CommRingCat.ofHom leftQuotient) (CommRingCat.ofHom rightQuotient)
private abbrev P : Type := ringCone.pt
private abbrev p := internal ringCone.fst.hom
private abbrev q := internal ringCone.snd.hom
private theorem compatible : p ≫ f = q ≫ g :=
  ConcreteCategory.hom_ext _ _ fun a ↦ a.2

private def carrierLimit : IsLimit (PullbackCone.mk p q compatible) :=
  (Types.pullbackLimitCone f g).isLimit

private abbrev Q := pullback (map f) (map g)
private abbrev comparison : D P ≅ Q := diskPullbackIso compatible carrierLimit

private def baseCoordinate : B := 4
private theorem base_ne_zero : baseCoordinate ≠ 0 := by decide

private def leftCoordinate : R := 4
private def rightCoordinate : S := 12
private theorem left_sq : leftCoordinate * leftCoordinate = 0 := by decide
private theorem right_sq : rightCoordinate * rightCoordinate = 0 := by decide

example : f leftCoordinate = baseCoordinate ∧ g rightCoordinate = baseCoordinate := by decide

example : ¬ Function.Injective f ∧ ¬ Function.Injective g := by
  constructor
  · intro h
    exact (by decide : (8 : R) ≠ 0) (h (by decide : f 8 = f 0))
  · intro h
    exact (by decide : (8 : S) ≠ 0) (h (by decide : g 8 = g 0))

private def coordinate : P := ⟨(leftCoordinate, rightCoordinate), by
  change leftQuotient leftCoordinate = rightQuotient rightCoordinate
  decide⟩
private theorem coordinate_sq : coordinate * coordinate = 0 :=
  Subtype.ext (Prod.ext left_sq right_sq)

private def point {A : Type} [CommRing A] (a : A) (ha : a * a = 0) : T ⟶ D A :=
  firstOrderInfinitesimals.lift (↾fun _ ↦ a) (ConcreteCategory.hom_ext _ _ (fun _ ↦ ha))

private theorem point_read {A : Type} [CommRing A] (a : A) (ha : a * a = 0) :
    ι A (point a ha PUnit.unit) = a :=
  congrArg (fun m : T ⟶ A ↦ m PUnit.unit) (firstOrderInfinitesimals.lift_ι _ _)

private abbrev x := point coordinate coordinate_sq PUnit.unit

example : ι R (pullback.fst (map f) (map g) (comparison.hom x)) = leftCoordinate := by
  have h := (diskPullbackIso_hom_fst_assoc compatible carrierLimit (ι R)).trans (map_ι p)
  exact (congrArg (fun m : D P ⟶ R ↦ m x) h).trans
    (congrArg p (point_read coordinate coordinate_sq))

example : ι S (pullback.snd (map f) (map g) (comparison.hom x)) = rightCoordinate := by
  have h := (diskPullbackIso_hom_snd_assoc compatible carrierLimit (ι S)).trans (map_ι q)
  exact (congrArg (fun m : D P ⟶ S ↦ m x) h).trans
    (congrArg q (point_read coordinate coordinate_sq))

private abbrev leftPoint := point leftCoordinate left_sq
private abbrev rightPoint := point rightCoordinate right_sq

private theorem compatiblePoints : leftPoint ≫ map f = rightPoint ≫ map g := by
  apply firstOrderInfinitesimals.hom_ext
  apply ConcreteCategory.hom_ext
  intro t
  cases t
  simp only [Category.assoc, map_ι]
  change f (ι R (leftPoint PUnit.unit)) = g (ι S (rightPoint PUnit.unit))
  rw [point_read, point_read]
  decide

private def y : Q := pullback.lift leftPoint rightPoint compatiblePoints PUnit.unit

example : p (ι P (comparison.inv y)) = leftCoordinate := by
  have h := congrArg (fun m : Q ⟶ R ↦ m y) (diskPullbackIso_inv_ι_fst compatible carrierLimit)
  have hy := congrArg (fun m : T ⟶ D R ↦ ι R (m PUnit.unit))
    (pullback.lift_fst leftPoint rightPoint compatiblePoints)
  exact h.trans (hy.trans (point_read leftCoordinate left_sq))

example : q (ι P (comparison.inv y)) = rightCoordinate := by
  have h := congrArg (fun m : Q ⟶ S ↦ m y) (diskPullbackIso_inv_ι_snd compatible carrierLimit)
  have hy := congrArg (fun m : T ⟶ D S ↦ ι S (m PUnit.unit))
    (pullback.lift_snd leftPoint rightPoint compatiblePoints)
  exact h.trans (hy.trans (point_read rightCoordinate right_sq))

example : f (ι R (pullback.fst (map f) (map g) y)) ≠ 0 := by
  have hy := congrArg (fun m : T ⟶ D R ↦ f (ι R (m PUnit.unit)))
    (pullback.lift_fst leftPoint rightPoint compatiblePoints)
  exact fun h ↦ base_ne_zero ((congrArg f (point_read leftCoordinate left_sq)).symm.trans
    (hy.symm.trans h))

example : comparison.inv (comparison.hom x) = x :=
  congrArg (fun m : D P ⟶ D P ↦ m x) comparison.hom_inv_id

example : comparison.hom (comparison.inv y) = y :=
  congrArg (fun m : Q ⟶ Q ↦ m y) comparison.inv_hom_id

end SquareZeroPullbackRingTest
