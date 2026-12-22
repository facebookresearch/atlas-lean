/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroProduct

/-!
# Ring naturality of the square-zero equalizer and its multiplication

A ring morphism takes square-zero coordinates to square-zero coordinates. The induced map
preserves the zero point and is functorial. For commutative ring objects it intertwines the
canonical multiplication on first-order infinitesimals via the Cartesian tensor of maps.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory
open CartesianMonoidalCategory (fst snd tensorHom_fst_assoc tensorHom_snd_assoc)
open scoped AddMonObj CommRingObj RingObj

namespace CategoryTheory.firstOrderInfinitesimals

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]

section Ring

variable {R S : C} [RingObj R] [RingObj S]
  [HasEqualizer (𝟙 R * 𝟙 R) (0 : R ⟶ R)] [HasEqualizer (𝟙 S * 𝟙 S) (0 : S ⟶ S)]

/-- The map of chosen square-zero equalizers induced by a morphism of ring objects. -/
def map (f : R ⟶ S) [IsRingHom f] : firstOrderInfinitesimals R ⟶ firstOrderInfinitesimals S :=
  lift (ι R ≫ f) (by rw [← MonObj.mul_comp, ι_mul_ι, AddMonObj.zero_comp])

/-- The induced map has the original ring morphism as its coordinate action. -/
@[reassoc (attr := simp)]
theorem map_ι (f : R ⟶ S) [IsRingHom f] : map f ≫ ι S = ι R ≫ f := lift_ι _ _

/-- The induced map preserves the distinguished zero point. -/
@[reassoc (attr := simp)]
theorem zero_map (f : R ⟶ S) [IsRingHom f] : zero R ≫ map f = zero S := by
  apply firstOrderInfinitesimals.hom_ext
  simp only [Category.assoc, map_ι, zero_ι_assoc, AddMonObj.zero_comp, zero_ι]

/-- The identity ring morphism induces the identity of the square-zero equalizer. -/
@[simp]
theorem map_id : map (𝟙 R) = 𝟙 (firstOrderInfinitesimals R) := by
  apply firstOrderInfinitesimals.hom_ext
  simp only [map_ι, Category.comp_id, Category.id_comp]

/-- The induced maps preserve composition of ring morphisms. -/
@[reassoc]
theorem map_comp {U : C} [RingObj U] [HasEqualizer (𝟙 U * 𝟙 U) (0 : U ⟶ U)]
    (f : R ⟶ S) (g : S ⟶ U) [IsRingHom f] [IsRingHom g] :
    map (f ≫ g) = map f ≫ map g := by
  apply firstOrderInfinitesimals.hom_ext
  simp only [Category.assoc, map_ι, map_ι_assoc]

end Ring

section CommRing

variable {R S : C} [CommRingObj R] [CommRingObj S]
  [HasEqualizer (𝟙 R * 𝟙 R) (0 : R ⟶ R)] [HasEqualizer (𝟙 S * 𝟙 S) (0 : S ⟶ S)]

/-- Multiplication of infinitesimals commutes with the induced map of equalizers. -/
@[reassoc]
theorem multiply_map (f : R ⟶ S) [IsRingHom f] :
    multiply R ≫ map f = (map f ⊗ₘ map f) ≫ multiply S := by
  apply firstOrderInfinitesimals.hom_ext
  simp only [Category.assoc, map_ι, multiply_ι_assoc, MonObj.mul_comp, multiply_ι,
    MonObj.comp_mul, tensorHom_fst_assoc, tensorHom_snd_assoc]

end CommRing

end CategoryTheory.firstOrderInfinitesimals
