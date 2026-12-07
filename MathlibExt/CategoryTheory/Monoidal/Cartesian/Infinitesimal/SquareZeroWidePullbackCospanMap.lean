/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroWidePullbackSelection

/-!
# Selected cospan morphisms of wide pullbacks of square-zero disks

A selector and compatible ring maps on the base and selected factors induce a map of
supplied carrier wide pullbacks. The disk comparison sends this map to the native wide
lift of the induced maps of disks. In particular the base map remains part of the lift
when the target family is empty.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory
open scoped AddMonObj RingObj

namespace CategoryTheory.firstOrderInfinitesimals

universe v u i j

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {I : Type i} {J : Type j} {B B' P Q : RingObjCat C} {R : I → RingObjCat C}
  {S : J → RingObjCat C} (sel : J → I)
  {f : ∀ i, R i ⟶ B} {f' : ∀ j, S j ⟶ B'}
  (g : B ⟶ B') (k : ∀ j, R (sel j) ⟶ S j)
  (comm : ∀ j, k j ≫ f' j = f (sel j) ≫ g)
  (b : P ⟶ B) (p : ∀ i, P ⟶ R i)
  (hp : ∀ i, (p i).hom ≫ (f i).hom = b.hom)
  (c : Q ⟶ B') (q : ∀ j, Q ⟶ S j)
  (hq : ∀ j, (q j).hom ≫ (f' j).hom = c.hom)
  (limQ : IsLimit (WidePullbackCone.mk c.hom (fun j ↦ (q j).hom) hq))

include comm hp in
private theorem changedLegs (j : J) : ((p (sel j) ≫ k j).hom) ≫ (f' j).hom = (b ≫ g).hom := by
  change ((p (sel j)).hom ≫ (k j).hom) ≫ (f' j).hom = b.hom ≫ g.hom
  rw [Category.assoc, show (k j).hom ≫ (f' j).hom = (f (sel j)).hom ≫ g.hom from
    congrArg RingObjCat.Hom.hom (comm j), ← Category.assoc, hp (sel j)]

/-- The ring map into the target limit with base leg `b ≫ g` and selected factor legs
`p (sel j) ≫ k j`, using the supplied carrier cone. -/
def wideRingPullbackCospanMap : P ⟶ Q :=
  wideRingPullbackSelect (id : J → J) (f := f') (b ≫ g) (fun j ↦ p (sel j) ≫ k j)
    (changedLegs sel g k comm b p hp) c q hq limQ

local notation "HasDisk[" X "]" => HasEqualizer (𝟙 X * 𝟙 X) (0 : X ⟶ X)
local notation "D[" X "]" => firstOrderInfinitesimals X

variable [HasDisk[B.X]] [HasDisk[B'.X]] [∀ i, HasDisk[(R i).X]] [∀ j, HasDisk[(S j).X]]

local notation "diskLegs[" fs "]" => (fun index ↦ map (RingObjCat.Hom.hom (fs index)))

variable [sourceWide : HasWidePullback D[B.X] (fun i : I ↦ D[(R i).X]) diskLegs[f]]
  [targetWide : HasWidePullback D[B'.X] (fun j : J ↦ D[(S j).X]) diskLegs[f']]

include comm in
/-- The wide lift of the original disk base and selected disk projections followed by
the induced base and factor maps of disks. -/
def diskWidePullbackCospanMap :
    @widePullback _ _ _ D[B.X] (fun i : I ↦ D[(R i).X]) diskLegs[f] sourceWide ⟶
      @widePullback _ _ _ D[B'.X] (fun j : J ↦ D[(S j).X]) diskLegs[f'] targetWide :=
  WidePullback.lift (arrows := diskLegs[f']) (WidePullback.base diskLegs[f] ≫ map g.hom)
    (fun j ↦ WidePullback.π diskLegs[f] (sel j) ≫ map (k j).hom) (by
      intro j
      rw [Category.assoc, ← map_comp]
      have h := congrArg (fun t : R (sel j) ⟶ B' ↦ map (RingObjCat.Hom.hom t)) (comm j)
      change map ((k j).hom ≫ (f' j).hom) = map ((f (sel j)).hom ≫ g.hom) at h
      rw [h, map_comp, ← Category.assoc, WidePullback.π_arrow])

variable [HasDisk[P.X]] [HasDisk[Q.X]]
  (limP : IsLimit (WidePullbackCone.mk b.hom (fun i ↦ (p i).hom) hp))

local notation "m" => wideRingPullbackCospanMap sel g k comm b p hp c q hq limQ

/-- The original wide pullback comparisons commute with a selected cospan morphism,
on both the changed base disk and every selected factor disk. -/
theorem diskWidePullbackIso_cospanMap :
    map (RingObjCat.Hom.hom m) ≫ (diskWidePullbackIso hq limQ).hom =
      (diskWidePullbackIso hp limP).hom ≫ diskWidePullbackCospanMap sel g k comm := by
  apply WidePullback.hom_ext diskLegs[f']
  · intro j
    simp only [Category.assoc, diskWidePullbackCospanMap, WidePullback.lift_π,
      diskWidePullbackIso_hom_π, diskWidePullbackIso_hom_π_assoc]
    rw [← map_comp, ← map_comp]
    change map ((m ≫ q j).hom) = map ((p (sel j) ≫ k j).hom)
    exact congrArg
      (fun t : P ⟶ S j ↦ map (RingObjCat.Hom.hom t))
      (wideRingPullbackSelect_π (id : J → J) (b ≫ g) (fun j ↦ p (sel j) ≫ k j)
        (changedLegs sel g k comm b p hp) c q hq limQ j)
  · simp only [Category.assoc, diskWidePullbackCospanMap, WidePullback.lift_base,
      diskWidePullbackIso_hom_base, diskWidePullbackIso_hom_base_assoc]
    rw [← map_comp, ← map_comp]
    change map ((m ≫ c).hom) = map ((b ≫ g).hom)
    unfold wideRingPullbackCospanMap
    rw [wideRingPullbackSelect_base]

end CategoryTheory.firstOrderInfinitesimals
