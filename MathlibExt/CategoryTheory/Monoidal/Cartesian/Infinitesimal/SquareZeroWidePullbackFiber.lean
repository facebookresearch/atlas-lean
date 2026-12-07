/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroWidePullbackRing

/-!
# Fibres of wide pullbacks of square-zero disks

At a fixed generalized point of the base disk, a point in the carrier disk consists of
one choice of a lift in each factor disk. Compatibility is with the prescribed base
point; the different choices in a factor are not identified.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory
open scoped RingObj

namespace CategoryTheory.firstOrderInfinitesimals

universe u v w

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {J : Type w} {B P : C} {R : J → C} [RingObj B] [RingObj P] [∀ j, RingObj (R j)]

local notation "HasDisk[" X "]" => HasEqualizer (𝟙 X * 𝟙 X) (0 : X ⟶ X)
local notation "D[" X "]" => firstOrderInfinitesimals X

variable [HasDisk[B]] [HasDisk[P]] [∀ j, HasDisk[R j]]
  {f : ∀ j, R j ⟶ B} [∀ j, IsRingHom (f j)]
  [HasWidePullback D[B] (fun j ↦ D[R j]) (fun j ↦ map (f j))]
  {b : P ⟶ B} {p : ∀ j, P ⟶ R j} [IsRingHom b] [∀ j, IsRingHom (p j)]
  (hp : ∀ j, p j ≫ f j = b) (h : IsLimit (WidePullbackCone.mk b p hp))

local notation "arrows" => (fun j ↦ map (f j))
local notation "e" => (diskWidePullbackIso hp h)

/-- The fibre of the original disk map at a generalized base point is the family of
actual factor lifts. The inverse uses the chosen wide pullback lift with that base leg
and then the inverse comparison. -/
def diskWidePullbackFiberEquiv {T : C} (a : T ⟶ D[B]) :
    {x : T ⟶ D[P] // x ≫ map b = a} ≃ (∀ j, {y : T ⟶ D[R j] // y ≫ map (f j) = a}) where
  toFun x j := ⟨x.val ≫ (e).hom ≫ WidePullback.π arrows j, by
    simpa only [Category.assoc, WidePullback.π_arrow, diskWidePullbackIso_hom_base]
      using x.property⟩
  invFun y := ⟨WidePullback.lift a (fun j ↦ (y j).val) (fun j ↦ (y j).property) ≫ (e).inv, by
    have hb : (e).inv ≫ map b = WidePullback.base arrows := by
      exact ((congrArg ((e).inv ≫ ·) (diskWidePullbackIso_hom_base hp h)).symm).trans
        ((e).inv_hom_id_assoc (WidePullback.base arrows))
    rw [Category.assoc, hb, WidePullback.lift_base]⟩
  left_inv x := by
    apply Subtype.ext
    change (WidePullback.lift a (fun j ↦ x.val ≫ (e).hom ≫ WidePullback.π arrows j) _ ≫ (e).inv) =
      x.val
    apply (cancel_mono (e).hom).mp
    rw [Category.assoc, (e).inv_hom_id, Category.comp_id]
    apply WidePullback.hom_ext arrows
    · intro j
      rw [WidePullback.lift_π, Category.assoc]
    · rw [WidePullback.lift_base, Category.assoc, diskWidePullbackIso_hom_base, x.property]
  right_inv y := by
    funext j
    apply Subtype.ext
    change (WidePullback.lift a (fun i ↦ (y i).val) (fun i ↦ (y i).property) ≫ (e).inv) ≫
      (e).hom ≫ WidePullback.π arrows j = _
    rw [Category.assoc, (e).inv_hom_id_assoc, WidePullback.lift_π]

/-- An empty family has exactly one lift over the prescribed base point. -/
@[instance_reducible]
def diskWidePullbackFiberUnique [IsEmpty J] {T : C} (a : T ⟶ D[B]) :
    Unique {x : T ⟶ D[P] // x ≫ map b = a} where
  default := (diskWidePullbackFiberEquiv hp h a).symm (fun j ↦ isEmptyElim j)
  uniq _ := (diskWidePullbackFiberEquiv hp h a).injective (funext fun j ↦ isEmptyElim j)

end CategoryTheory.firstOrderInfinitesimals
