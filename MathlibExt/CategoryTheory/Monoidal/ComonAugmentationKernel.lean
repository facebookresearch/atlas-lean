/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Monoidal.ComonSkewPrimitives

/-!
# Augmentation kernels and counit descent

The augmentation object is the native kernel of the counit. A point with
counit one supplies its actual splitting. The skew-primitive equation forces
the counit to vanish when both chosen points have counit one, so skew
primitives descend canonically to the augmentation kernel.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped ComonObj

universe u v

namespace CategoryTheory.ComonObj.Augmentation

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [HasKernels C] {A B : C} [ComonObj A] [ComonObj B]

/-- The augmentation kernel uses the original counit. -/
abbrev object (A : C) [ComonObj A] : C := kernel ε[A]

/-- Inclusion of the augmentation kernel into the original comonoid. -/
def ι (A : C) [ComonObj A] : object A ⟶ A := kernel.ι ε[A]

/-- A native comonoid map induces the map of augmentation kernels. -/
def map (f : A ⟶ B) [IsComonHom f] : object A ⟶ object B :=
  kernel.map ε[A] ε[B] f (𝟙 (𝟙_ C)) (by simp)

/-- The map retains its original underlying morphism after inclusion. -/
@[reassoc (attr := simp)]
theorem map_ι (f : A ⟶ B) [IsComonHom f] :
    map f ≫ ι B = ι A ≫ f := kernel.lift_ι _ _ _

attribute [local instance] ComonObj.instTensorUnit

/-- Project away from a point with counit one. -/
def projection (g : 𝟙_ C ⟶ A) : A ⟶ A := 𝟙 A - ε[A] ≫ g

/-- The projection has zero counit. -/
theorem projection_counit (g : 𝟙_ C ⟶ A) [IsComonHom g] :
    projection g ≫ ε[A] = 0 := by
  simp [projection, Preadditive.sub_comp, Category.assoc]

/-- The actual projection descends to a retraction of augmentation inclusion. -/
def retraction (g : 𝟙_ C ⟶ A) [IsComonHom g] : A ⟶ object A :=
  kernel.lift _ (projection g) (projection_counit g)

/-- Retraction followed by inclusion is the prescribed projection. -/
@[reassoc (attr := simp)]
theorem retraction_ι (g : 𝟙_ C ⟶ A) [IsComonHom g] :
    retraction g ≫ ι A = projection g := kernel.lift_ι _ _ _

/-- The augmentation inclusion is split by this retraction. -/
@[simp]
theorem ι_retraction (g : 𝟙_ C ⟶ A) [IsComonHom g] :
    ι A ≫ retraction g = 𝟙 (object A) := by
  apply (cancel_mono (kernel.ι ε[A])).mp
  rw [Category.assoc, retraction_ι]
  simp [projection, Preadditive.comp_sub, ← Category.assoc, ι, kernel.condition]

/-- The original identity decomposes into the augmentation projection and the point. -/
theorem splitting (g : 𝟙_ C ⟶ A) [IsComonHom g] :
    retraction g ≫ ι A + ε[A] ≫ g = 𝟙 A := by
  rw [retraction_ι, projection, sub_add_cancel]

/-- Point-preserving comonoid morphisms intertwine the actual projections. -/
theorem projection_naturality (g : 𝟙_ C ⟶ A) (g' : 𝟙_ C ⟶ B)
    (f : A ⟶ B) [IsComonHom f] (hg : g ≫ f = g') :
    projection g ≫ f = f ≫ projection g' := by
  simp only [projection, Preadditive.sub_comp, Preadditive.comp_sub,
    Category.id_comp, Category.comp_id, Category.assoc, hg]
  rw [IsComonHom.hom_counit_assoc]

/-- The chosen augmentation retractions are natural for point-preserving maps. -/
@[reassoc]
theorem retraction_naturality (g : 𝟙_ C ⟶ A) (g' : 𝟙_ C ⟶ B)
    [IsComonHom g] [IsComonHom g'] (f : A ⟶ B) [IsComonHom f]
    (hg : g ≫ f = g') :
    retraction g ≫ map f = f ≫ retraction g' := by
  apply (cancel_mono (kernel.ι ε[B])).mp
  rw [Category.assoc, map_ι, ← Category.assoc, retraction_ι,
    Category.assoc, retraction_ι, projection_naturality g g' f hg]

end CategoryTheory.ComonObj.Augmentation

namespace CategoryTheory.ComonObj.SkewPrimitives

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  {A : C} [ComonObj A]

private theorem rightInsertion_counit (h : 𝟙_ C ⟶ A) (hh : h ≫ ε[A] = 𝟙 (𝟙_ C)) :
    rightInsertion h ≫ A ◁ ε[A] ≫ (ρ_ A).hom = 𝟙 A := by
  calc
    _ = (ρ_ A).inv ≫ A ◁ (h ≫ ε[A]) ≫ (ρ_ A).hom := by
      simp only [rightInsertion, id_tensorHom, whiskerLeft_comp, Category.assoc]
    _ = 𝟙 A := by rw [hh, whiskerLeft_id]; simp

private theorem leftInsertion_counit (g : 𝟙_ C ⟶ A) :
    leftInsertion g ≫ A ◁ ε[A] ≫ (ρ_ A).hom = ε[A] ≫ g := by
  simp only [leftInsertion, Category.assoc]
  rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id,
    Category.id_comp, tensorHom_def', Category.assoc, rightUnitor_naturality,
    unitors_equal, leftUnitor_naturality_assoc]
  simp

/-- For points with counit one, the skew equation forces the counit to vanish.
No counit condition on the skew morphism is supplied. -/
theorem counit_eq_zero (g h : 𝟙_ C ⟶ A)
    (hg : g ≫ ε[A] = 𝟙 (𝟙_ C)) (hh : h ≫ ε[A] = 𝟙 (𝟙_ C))
    {X : C} (a : X ⟶ A) (ha : a ≫ equation g h = 0) : a ≫ ε[A] = 0 := by
  have he := congrArg (fun k : X ⟶ A ⊗ A => k ≫ A ◁ ε[A] ≫ (ρ_ A).hom)
    ((condition_iff g h a).mp ha)
  simp only [Category.assoc, ComonObj.comul_counit_assoc,
    Iso.inv_hom_id, Category.comp_id, Preadditive.add_comp,
    rightInsertion_counit h hh, leftInsertion_counit] at he
  have hz : a ≫ ε[A] ≫ g = 0 :=
    add_left_cancel (by simpa only [add_zero] using he.symm)
  have hz' := congrArg (fun k : X ⟶ A => k ≫ ε[A]) hz
  simpa only [Category.assoc, hg, Category.comp_id, zero_comp] using hz'

attribute [local instance] ComonObj.instTensorUnit

variable [HasKernels C]

/-- Skew primitives descend to augmentation from the proved counit vanishing. -/
def toAugmentation (g h : 𝟙_ C ⟶ A) [IsComonHom g] [IsComonHom h] :
    object g h ⟶ Augmentation.object A :=
  kernel.lift _ (ι g h) (counit_eq_zero g h
    (by simpa using IsComonHom.hom_counit g)
    (by simpa using IsComonHom.hom_counit h)
    (ι g h) (kernel.condition (equation g h)))

/-- Augmentation descent preserves the original skew inclusion. -/
@[reassoc (attr := simp)]
theorem toAugmentation_ι (g h : 𝟙_ C ⟶ A) [IsComonHom g] [IsComonHom h] :
    toAugmentation g h ≫ Augmentation.ι A = ι g h := kernel.lift_ι _ _ _

/-- Skew-to-augmentation descent is natural for point-preserving comonoid maps. -/
@[reassoc]
theorem toAugmentation_naturality {B : C} [ComonObj B]
    (g h : 𝟙_ C ⟶ A) (g' h' : 𝟙_ C ⟶ B)
    [IsComonHom g] [IsComonHom h] [IsComonHom g'] [IsComonHom h']
    (f : A ⟶ B) [IsComonHom f] (hg : g ≫ f = g') (hh : h ≫ f = h') :
    map g h g' h' f hg hh ≫ toAugmentation g' h' =
      toAugmentation g h ≫ Augmentation.map f := by
  apply (cancel_mono (kernel.ι ε[B])).mp
  rw [Category.assoc, toAugmentation_ι, map_ι,
    Category.assoc, Augmentation.map_ι, ← Category.assoc, toAugmentation_ι]

end CategoryTheory.ComonObj.SkewPrimitives
