/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroProduct

/-!
# Associativity and commutativity of the square-zero product

For the chosen square-zero disk of a commutative ring object in a Cartesian monoidal category,
the restricted multiplication is associative with respect to the Cartesian associator and
invariant under the exchange of the two factors. These laws do not specify a unit on the disk.
-/

@[expose] public section

noncomputable section

namespace CategoryTheory.firstOrderInfinitesimals

open Category Limits MonoidalCategory CartesianMonoidalCategory
open scoped CommRingObj RingObj

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  (R : C) [CommRingObj R] [HasEqualizer (𝟙 R * 𝟙 R) (0 : R ⟶ R)]

local notation "D" => firstOrderInfinitesimals R
local notation "product" => multiply R

/-- The square-zero product is associative: multiplying the first two disk factors and then
multiplying by the third agrees with reassociating and multiplying the last two first. -/
@[reassoc]
theorem multiply_assoc :
    product ▷ D ≫ product = (α_ D D D).hom ≫ D ◁ product ≫ product := by
  apply firstOrderInfinitesimals.hom_ext
  simp only [Category.assoc, multiply_ι, MonObj.comp_mul, whiskerRight_fst_assoc,
    whiskerRight_snd_assoc, whiskerLeft_fst_assoc, whiskerLeft_snd_assoc,
    associator_hom_fst_assoc, associator_hom_snd_fst_assoc, associator_hom_snd_snd_assoc]
  exact mul_assoc _ _ _

/-- Exchanging the two factors by the Cartesian braiding does not change their square-zero
product. -/
@[reassoc (attr := simp)]
theorem braiding_hom_multiply : (β_ D D).hom ≫ product = product := by
  apply firstOrderInfinitesimals.hom_ext
  simp only [Category.assoc, multiply_ι, MonObj.comp_mul, braiding_hom_fst_assoc,
    braiding_hom_snd_assoc]
  exact mul_comm _ _

/-- Exchanging the factors by the inverse Cartesian braiding also fixes their square-zero
product. -/
@[reassoc (attr := simp)]
theorem braiding_inv_multiply : (β_ D D).inv ≫ product = product := by
  calc
    (β_ D D).inv ≫ product = (β_ D D).inv ≫ (β_ D D).hom ≫ product :=
      congrArg (fun f ↦ (β_ D D).inv ≫ f) (braiding_hom_multiply R).symm
    _ = product := Iso.inv_hom_id_assoc _ _

end CategoryTheory.firstOrderInfinitesimals
