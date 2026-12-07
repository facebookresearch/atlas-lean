/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroWidePullbackRing

/-!
# Selecting factors in a wide pullback of rings and their disks

Over a fixed base, selecting factors induces a ring morphism between supplied carrier wide
pullbacks. The comparison for square-zero disks takes this morphism to the native wide
pullback lift of the selected disk projections and the unchanged base projection.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory
open scoped AddMonObj MonObj RingObj

namespace CategoryTheory.firstOrderInfinitesimals

universe v u w x

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {I : Type w} {J : Type x} {B P Q : RingObjCat C} {R : I → RingObjCat C}
  (select : J → I) {f : ∀ i, R i ⟶ B} (b : P ⟶ B) (p : ∀ i, P ⟶ R i)
  (hp : ∀ i, (p i).hom ≫ (f i).hom = b.hom)
  (c : Q ⟶ B) (q : ∀ j, Q ⟶ R (select j))
  (hq : ∀ j, (q j).hom ≫ (f (select j)).hom = c.hom)
  (limQ : IsLimit (WidePullbackCone.mk c.hom (fun j ↦ (q j).hom) hq))

/-- Reindex the carrier by retaining the base leg and selecting the given factor legs.
The target limit detects the ring operations through the base and all its factors. -/
def wideRingPullbackSelect : P ⟶ Q where
  hom := WidePullbackCone.IsLimit.lift limQ b.hom (fun j ↦ (p (select j)).hom)
    (fun j ↦ hp (select j))
  isRingHom := by
    let m : P.X ⟶ Q.X := WidePullbackCone.IsLimit.lift limQ b.hom
      (fun j ↦ (p (select j)).hom) (fun j ↦ hp (select j))
    have hb : m ≫ c.hom = b.hom := WidePullbackCone.IsLimit.lift_base limQ _ _ _
    have hf (j : J) : m ≫ (q j).hom = (p (select j)).hom :=
      WidePullbackCone.IsLimit.lift_π limQ _ _ _ j
    let : IsRingHom (m ≫ c.hom) := hb.symm ▸ b.isRingHom
    let (j : J) : IsRingHom (m ≫ (q j).hom) := (hf j).symm ▸ (p (select j)).isRingHom
    have hzero {E : C} [RingObj E] (e : Q.X ⟶ E) [IsRingHom e] [IsRingHom (m ≫ e)] :
        (ζ ≫ m) ≫ e = ζ ≫ e := by
      rw [Category.assoc, IsAddMonHom.zero_hom (m ≫ e), IsAddMonHom.zero_hom e]
    have hone {E : C} [RingObj E] (e : Q.X ⟶ E) [IsRingHom e] [IsRingHom (m ≫ e)] :
        (η ≫ m) ≫ e = η ≫ e := by
      rw [Category.assoc, IsMonHom.one_hom (m ≫ e), IsMonHom.one_hom e]
    have hadd {E : C} [RingObj E] (e : Q.X ⟶ E) [IsRingHom e] [IsRingHom (m ≫ e)] :
        (σ ≫ m) ≫ e = ((m ⊗ₘ m) ≫ σ) ≫ e := by
      simp only [Category.assoc]
      rw [IsAddMonHom.add_hom (m ≫ e), IsAddMonHom.add_hom e, ← Category.assoc,
        tensorHom_comp_tensorHom]
    have hmul {E : C} [RingObj E] (e : Q.X ⟶ E) [IsRingHom e] [IsRingHom (m ≫ e)] :
        (μ ≫ m) ≫ e = ((m ⊗ₘ m) ≫ μ) ≫ e := by
      simp only [Category.assoc]
      rw [IsMonHom.mul_hom (m ≫ e), IsMonHom.mul_hom e, ← Category.assoc,
        tensorHom_comp_tensorHom]
    exact
      { zero_hom := WidePullbackCone.IsLimit.hom_ext limQ (hzero c.hom)
          (fun j ↦ hzero (q j).hom)
        one_hom := WidePullbackCone.IsLimit.hom_ext limQ (hone c.hom)
          (fun j ↦ hone (q j).hom)
        add_hom := WidePullbackCone.IsLimit.hom_ext limQ (hadd c.hom)
          (fun j ↦ hadd (q j).hom)
        mul_hom := WidePullbackCone.IsLimit.hom_ext limQ (hmul c.hom)
          (fun j ↦ hmul (q j).hom) }

local notation "m" => wideRingPullbackSelect select b p hp c q hq limQ

/-- Selecting factors leaves the original carrier base leg unchanged. -/
theorem wideRingPullbackSelect_base : m ≫ c = b :=
  RingObjCat.hom_ext (WidePullbackCone.IsLimit.lift_base limQ _ _ _)

/-- The carrier factor leg is the indicated projection of the original wide pullback. -/
theorem wideRingPullbackSelect_π (j : J) : m ≫ q j = p (select j) :=
  RingObjCat.hom_ext (WidePullbackCone.IsLimit.lift_π limQ _ _ _ j)

local notation "HasDisk[" A "]" => HasEqualizer (𝟙 A * 𝟙 A) (0 : A ⟶ A)
local notation "D[" A "]" => firstOrderInfinitesimals A
local notation "a" => (fun i ↦ map (RingObjCat.Hom.hom (f i)))
local notation "a'" => (fun j ↦ map (RingObjCat.Hom.hom (f (select j))))

variable [HasDisk[B.X]] [∀ i, HasDisk[(R i).X]] [HasDisk[P.X]] [HasDisk[Q.X]]
  (limP : IsLimit (WidePullbackCone.mk b.hom (fun i ↦ (p i).hom) hp))

/-- Under the native disk comparisons, carrier selection becomes the wide lift of the same
base leg and the selected disk factor legs. No injectivity or surjectivity is needed. -/
theorem diskWidePullbackIso_select
    [HasWidePullback D[B.X] (fun i : I ↦ D[(R i).X]) a]
    [HasWidePullback D[B.X] (fun j : J ↦ D[(R (select j)).X]) a'] :
    map (RingObjCat.Hom.hom m) ≫
        (diskWidePullbackIso (f := fun j : J ↦ (f (select j)).hom) hq limQ).hom =
      (diskWidePullbackIso (f := fun i : I ↦ (f i).hom) hp limP).hom ≫
        WidePullback.lift (arrows := a') (WidePullback.base a)
          (fun j ↦ WidePullback.π a (select j)) (fun j ↦ WidePullback.π_arrow a (select j)) := by
  apply WidePullback.hom_ext a'
  · intro j
    simp only [Category.assoc, diskWidePullbackIso_hom_π, WidePullback.lift_π]
    rw [← map_comp]
    change map ((m ≫ q j).hom) = map (p (select j)).hom
    rw [wideRingPullbackSelect_π]
  · simp only [Category.assoc, diskWidePullbackIso_hom_base, WidePullback.lift_base]
    rw [← map_comp]
    change map ((m ≫ c).hom) = map b.hom
    rw [wideRingPullbackSelect_base]

end CategoryTheory.firstOrderInfinitesimals
