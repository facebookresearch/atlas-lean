/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroWidePullbackRing

/-!
# Multiplication on a wide pullback of square-zero disks

Over a commutative base, the products in the factors and in the base form a compatible
wide pullback coordinate system. If a factor is specified, its product also supplies
the base leg when the base is not commutative. In either case the disk comparison for
a commutative carrier pullback preserves the indicated product.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory
open CartesianMonoidalCategory (fst snd tensorHom_fst_assoc tensorHom_snd_assoc)
open scoped RingObj CommRingObj

namespace CategoryTheory.firstOrderInfinitesimals

universe v u w

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {J : Type w} {B : C} {R : J → C} [∀ j, CommRingObj (R j)]

local notation "HasDisk[" R "]" => HasEqualizer (𝟙 R * 𝟙 R) (0 : R ⟶ R)
local notation "D[" R "]" => firstOrderInfinitesimals R

section CommutativeBase

variable [CommRingObj B] [HasDisk[B]] [∀ j, HasDisk[R j]]
  (f : ∀ j, R j ⟶ B) [∀ j, IsRingHom (f j)]
  [HasWidePullback D[B] (fun j ↦ D[R j]) (fun j ↦ map (f j))]

local notation "maps" => (fun j ↦ map (f j))
local notation "Q" => widePullback D[B] (fun j ↦ D[R j]) maps
local notation "qb" => WidePullback.base maps
local notation "qπ" => WidePullback.π maps

/-- Multiply the base and every factor using their own disk multiplications, then lift. -/
def diskWidePullbackMultiply : Q ⊗ Q ⟶ Q :=
  WidePullback.lift ((qb ⊗ₘ qb) ≫ multiply B) (fun j ↦ (qπ j ⊗ₘ qπ j) ≫ multiply (R j)) (by
    intro j
    simp only [Category.assoc, multiply_map, tensorHom_comp_tensorHom_assoc,
      WidePullback.π_arrow])

/-- The base leg of the product multiplies the two base legs. -/
@[reassoc (attr := simp)]
theorem diskWidePullbackMultiply_base : diskWidePullbackMultiply f ≫ qb =
    (qb ⊗ₘ qb) ≫ multiply B := WidePullback.lift_base _ _ _ _

/-- A factor projection of the product multiplies the two factor projections. -/
@[reassoc (attr := simp)]
theorem diskWidePullbackMultiply_π (j : J) : diskWidePullbackMultiply f ≫ qπ j =
    (qπ j ⊗ₘ qπ j) ≫ multiply (R j) := WidePullback.lift_π _ _ _ _ j

variable {f} {P : C} [CommRingObj P] [HasDisk[P]]
  {b : P ⟶ B} {p : ∀ j, P ⟶ R j} [IsRingHom b] [∀ j, IsRingHom (p j)]
  (hp : ∀ j, p j ≫ f j = b) (h : IsLimit (WidePullbackCone.mk b p hp))

/-- The wide carrier comparison transports the original disk multiplication to the lift
of the base and factor products. This includes an empty family of factors. -/
theorem multiply_diskWidePullbackIso_hom : multiply P ≫ (diskWidePullbackIso hp h).hom =
    ((diskWidePullbackIso hp h).hom ⊗ₘ (diskWidePullbackIso hp h).hom) ≫
      diskWidePullbackMultiply f := by
  apply WidePullback.hom_ext maps
  · intro j
    simp only [Category.assoc, diskWidePullbackIso_hom_π, diskWidePullbackMultiply_π,
      tensorHom_comp_tensorHom_assoc, multiply_map]
  · simp only [Category.assoc, diskWidePullbackIso_hom_base, diskWidePullbackMultiply_base,
      tensorHom_comp_tensorHom_assoc, multiply_map]

end CommutativeBase

section SpecifiedFactor

variable [RingObj B] [HasDisk[B]] [∀ j, HasDisk[R j]]
  (f : ∀ j, R j ⟶ B) [∀ j, IsRingHom (f j)]
  [HasWidePullback D[B] (fun j ↦ D[R j]) (fun j ↦ map (f j))]

local notation "maps" => (fun j ↦ map (f j))
local notation "Q" => widePullback D[B] (fun j ↦ D[R j]) maps
local notation "qb" => WidePullback.base maps
local notation "qπ" => WidePullback.π maps
local notation "productAt[" j "]" => ((qπ j ⊗ₘ qπ j) ≫ multiply (R j))

private theorem productAt_coordinate (j : J) : productAt[j] ≫ map (f j) ≫ ι B =
    (fst Q Q ≫ qb ≫ ι B) * (snd Q Q ≫ qb ≫ ι B) := by
  have hc : qπ j ≫ ι (R j) ≫ f j = qb ≫ ι B := by
    have he := congrArg (fun k : Q ⟶ D[B] ↦ k ≫ ι B) (WidePullback.π_arrow maps j)
    simpa only [Category.assoc, map_ι] using he
  simp only [Category.assoc, map_ι, multiply_ι_assoc, MonObj.mul_comp, MonObj.comp_mul,
    tensorHom_fst_assoc, tensorHom_snd_assoc, hc]

/-- With a specified factor, use its product to supply the base leg of the wide lift.
The base ring need not be commutative. -/
def diskWidePullbackMultiplyAt (j₀ : J) : Q ⊗ Q ⟶ Q :=
  WidePullback.lift (productAt[j₀] ≫ map (f j₀)) (fun j ↦ productAt[j]) (by
    intro j
    apply firstOrderInfinitesimals.hom_ext
    simpa only [Category.assoc] using
      (productAt_coordinate f j).trans (productAt_coordinate f j₀).symm)

/-- The product's base leg is induced by the specified factor product. -/
@[reassoc (attr := simp)]
theorem diskWidePullbackMultiplyAt_base (j₀ : J) : diskWidePullbackMultiplyAt f j₀ ≫ qb =
    productAt[j₀] ≫ map (f j₀) := WidePullback.lift_base _ _ _ _

/-- Every factor projection of the lift is its original disk product. -/
@[reassoc (attr := simp)]
theorem diskWidePullbackMultiplyAt_π (j₀ j : J) : diskWidePullbackMultiplyAt f j₀ ≫ qπ j =
    productAt[j] := WidePullback.lift_π _ _ _ _ j

variable {f} {P : C} [CommRingObj P] [HasDisk[P]]
  {b : P ⟶ B} {p : ∀ j, P ⟶ R j} [IsRingHom b] [∀ j, IsRingHom (p j)]
  (hp : ∀ j, p j ≫ f j = b) (h : IsLimit (WidePullbackCone.mk b p hp))

/-- The wide carrier comparison transports disk multiplication to the lift using a
specified factor for its base leg, without commutativity of the base. -/
theorem multiply_diskWidePullbackIso_hom_at (j₀ : J) :
    multiply P ≫ (diskWidePullbackIso hp h).hom =
      ((diskWidePullbackIso hp h).hom ⊗ₘ (diskWidePullbackIso hp h).hom) ≫
        diskWidePullbackMultiplyAt f j₀ := by
  let a := multiply P ≫ (diskWidePullbackIso hp h).hom
  let b' := ((diskWidePullbackIso hp h).hom ⊗ₘ (diskWidePullbackIso hp h).hom) ≫
    diskWidePullbackMultiplyAt f j₀
  have he (j : J) : a ≫ qπ j = b' ≫ qπ j := by
    simp only [a, b', Category.assoc, diskWidePullbackIso_hom_π, diskWidePullbackMultiplyAt_π,
      tensorHom_comp_tensorHom_assoc, multiply_map]
  refine WidePullback.hom_ext maps a b' he ?_
  simpa only [Category.assoc, WidePullback.π_arrow] using
    congrArg (fun k ↦ k ≫ map (f j₀)) (he j₀)

end SpecifiedFactor

end CategoryTheory.firstOrderInfinitesimals
