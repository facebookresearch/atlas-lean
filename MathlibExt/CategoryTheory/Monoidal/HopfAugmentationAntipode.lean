/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Monoidal.ComonAugmentationKernel
public import MathlibExt.CategoryTheory.Monoidal.HopfSkewPrimitiveAntipode

/-!
# Antipodes on augmentation kernels

The native antipode preserves the actual counit, so it restricts to its
kernel. This restriction commutes with native Hopf morphisms and with
skew-to-augmentation descent. The splitting at a group-like point is
transported to the splitting at its actual antipode image.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped ComonObj HopfObj

universe u v

namespace CategoryTheory.ComonObj.Augmentation

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [BraidedCategory C] [HasKernels C] {A B : C} [HopfObj A] [HopfObj B]

/-- The native antipode restricts to the actual augmentation kernel. -/
def antipode (A : C) [HopfObj A] : object A ⟶ object A :=
  kernel.lift _ (ι A ≫ 𝒮[A]) (by
    simp only [Category.assoc, HopfObj.antipode_counit, ι, kernel.condition])

/-- The restriction retains the original Hopf antipode after inclusion. -/
@[reassoc (attr := simp)]
theorem antipode_ι : antipode A ≫ ι A = ι A ≫ 𝒮[A] := kernel.lift_ι _ _ _

/-- Native Hopf morphisms commute with augmentation antipode restriction. -/
@[reassoc]
theorem antipode_naturality (f : A ⟶ B) [IsBimonHom f] :
    map f ≫ antipode B = antipode A ≫ map f := by
  apply (cancel_mono (kernel.ι ε[B])).mp
  rw [Category.assoc, antipode_ι, ← Category.assoc, map_ι,
    Category.assoc, map_ι, ← Category.assoc, antipode_ι]
  simpa only [Category.assoc] using
    congrArg (fun k : A ⟶ B => ι A ≫ k) (HopfObj.hom_antipode f)

attribute [local instance] ComonObj.instTensorUnit

/-- The antipode transports the actual augmentation projection to the
projection at the antipode image of the chosen point. -/
theorem projection_antipode (g : 𝟙_ C ⟶ A) :
    projection g ≫ 𝒮[A] = 𝒮[A] ≫ projection (SkewPrimitives.antipodePoint g) := by
  simp only [projection, SkewPrimitives.antipodePoint, Preadditive.sub_comp,
    Preadditive.comp_sub, Category.id_comp, Category.comp_id, Category.assoc]
  rw [HopfObj.antipode_counit_assoc]

/-- The actual split retractions are transported along the restricted antipode. -/
@[reassoc]
theorem retraction_antipode (g : 𝟙_ C ⟶ A) [IsComonHom g] :
    retraction g ≫ antipode A = 𝒮[A] ≫ retraction (SkewPrimitives.antipodePoint g) := by
  apply (cancel_mono (kernel.ι ε[A])).mp
  rw [Category.assoc, antipode_ι, ← Category.assoc, retraction_ι,
    Category.assoc, retraction_ι, projection_antipode]

/-- The proved skew-to-augmentation descent intertwines the actual antipodes. -/
@[reassoc]
theorem skewDescent_antipode (g h : 𝟙_ C ⟶ A) [IsComonHom g] [IsComonHom h] :
    SkewPrimitives.antipode g h ≫
        SkewPrimitives.toAugmentation (SkewPrimitives.antipodePoint h)
          (SkewPrimitives.antipodePoint g) =
      SkewPrimitives.toAugmentation g h ≫ antipode A := by
  apply (cancel_mono (kernel.ι ε[A])).mp
  rw [Category.assoc, SkewPrimitives.toAugmentation_ι, SkewPrimitives.antipode_ι,
    Category.assoc, antipode_ι, ← Category.assoc, SkewPrimitives.toAugmentation_ι]

end CategoryTheory.ComonObj.Augmentation
