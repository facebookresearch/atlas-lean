/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroPullbackRing

/-!
# Multiplication on the pullback of square-zero disks

The products of the two projected pairs are compatible after inclusion into the common target
ring. They therefore determine a product on the chosen pullback of disks. The two source rings
are commutative, but the common target need not be. For a supplied commutative carrier pullback,
the disk comparison intertwines this product with the disk product of the pullback ring.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory
open CartesianMonoidalCategory (tensorHom_fst_assoc tensorHom_snd_assoc)
open scoped RingObj CommRingObj

namespace CategoryTheory.firstOrderInfinitesimals

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]

local notation "HasDisk[" R "]" => HasEqualizer (𝟙 R * 𝟙 R) (0 : R ⟶ R)
local notation "D[" R "]" => firstOrderInfinitesimals R

variable {R S A : C} [CommRingObj R] [CommRingObj S] [RingObj A]
  [HasDisk[R]] [HasDisk[S]] [HasDisk[A]]
  (f : R ⟶ A) (g : S ⟶ A) [IsRingHom f] [IsRingHom g] [HasPullback (map f) (map g)]

local notation "Q" => pullback (map f) (map g)
local notation "left" => pullback.fst (map f) (map g)
local notation "right" => pullback.snd (map f) (map g)

/-- The multiplication on the disk pullback pairs the products of its two projections. -/
def diskPullbackMultiply : Q ⊗ Q ⟶ Q :=
  pullback.lift ((left ⊗ₘ left) ≫ multiply R) ((right ⊗ₘ right) ≫ multiply S) (by
    apply firstOrderInfinitesimals.hom_ext
    have hc : left ≫ ι R ≫ f = right ≫ ι S ≫ g := by
      have h := congrArg (fun u : Q ⟶ D[A] ↦ u ≫ ι A)
        (show left ≫ map f = right ≫ map g from pullback.condition)
      simpa only [Category.assoc, map_ι] using h
    simp only [Category.assoc, map_ι, multiply_ι_assoc, MonObj.mul_comp, MonObj.comp_mul,
      tensorHom_fst_assoc, tensorHom_snd_assoc, hc])

/-- The left projection of the product is multiplication of the left projections. -/
@[reassoc (attr := simp)]
theorem diskPullbackMultiply_fst : diskPullbackMultiply f g ≫ left =
    (left ⊗ₘ left) ≫ multiply R := pullback.lift_fst _ _ _

/-- The right projection of the product is multiplication of the right projections. -/
@[reassoc (attr := simp)]
theorem diskPullbackMultiply_snd : diskPullbackMultiply f g ≫ right =
    (right ⊗ₘ right) ≫ multiply S := pullback.lift_snd _ _ _

variable {f g} {P : C} [CommRingObj P] [HasDisk[P]]
  {p : P ⟶ R} {q : P ⟶ S} [IsRingHom p] [IsRingHom q]
  (w : p ≫ f = q ≫ g) (h : IsLimit (PullbackCone.mk p q w))

/-- The carrier pullback comparison intertwines the two native disk multiplications. -/
theorem multiply_diskPullbackIso_hom :
    multiply P ≫ (diskPullbackIso w h).hom =
      ((diskPullbackIso w h).hom ⊗ₘ (diskPullbackIso w h).hom) ≫ diskPullbackMultiply f g := by
  apply pullback.hom_ext
  · simp only [Category.assoc, diskPullbackIso_hom_fst, diskPullbackMultiply_fst,
      tensorHom_comp_tensorHom_assoc, multiply_map]
  · simp only [Category.assoc, diskPullbackIso_hom_snd, diskPullbackMultiply_snd,
      tensorHom_comp_tensorHom_assoc, multiply_map]

end CategoryTheory.firstOrderInfinitesimals
