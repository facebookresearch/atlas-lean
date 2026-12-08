/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Monoidal.ComonSkewPrimitiveQuotient
public import Mathlib.CategoryTheory.Monoidal.Hopf_

/-!
# Antipodes on skew-primitive kernels

The native antihomomorphism formula for the Hopf coproduct reverses the two
chosen points. It therefore yields a map on actual skew-primitive kernels.
The point difference maps to the negative reversed difference, which proves
descent to normalized classes. All these maps use the given source Hopf
object and its native antipode.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped ComonObj MonObj HopfObj

universe u v

namespace CategoryTheory.ComonObj.SkewPrimitives

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [BraidedCategory C] {A B : C} [HopfObj A] [HopfObj B]

/-- The antipode image of a chosen point. -/
def antipodePoint (g : 𝟙_ C ⟶ A) : 𝟙_ C ⟶ A := g ≫ 𝒮[A]

private theorem leftInsertion_braiding (g : 𝟙_ C ⟶ A) :
    leftInsertion g ≫ (β_ A A).hom = rightInsertion g := by
  rw [leftInsertion, rightInsertion, tensorHom_id, id_tensorHom,
    Category.assoc, BraidedCategory.braiding_naturality_left,
    braiding_tensorUnit_left]
  simp

private theorem rightInsertion_braiding (h : 𝟙_ C ⟶ A) :
    rightInsertion h ≫ (β_ A A).hom = leftInsertion h := by
  rw [rightInsertion, leftInsertion, id_tensorHom, tensorHom_id,
    Category.assoc, BraidedCategory.braiding_naturality_right,
    braiding_tensorUnit_right]
  simp

/-- The native antipode transports the skew equation with the two points reversed. -/
@[reassoc]
theorem equation_antipode (g h : 𝟙_ C ⟶ A) :
    𝒮[A] ≫ equation (antipodePoint h) (antipodePoint g) =
      equation g h ≫ (β_ A A).hom ≫ (𝒮[A] ⊗ₘ 𝒮[A]) := by
  simp only [equation, Preadditive.comp_sub, Preadditive.comp_add,
    Preadditive.sub_comp, Preadditive.add_comp, Category.assoc]
  rw [HopfObj.antipode_comul,
    ← rightInsertion_naturality g (antipodePoint g) 𝒮[A] rfl,
    ← leftInsertion_naturality h (antipodePoint h) 𝒮[A] rfl]
  rw [← Category.assoc (rightInsertion h), rightInsertion_braiding,
    ← Category.assoc (leftInsertion g), leftInsertion_braiding]
  abel

attribute [local instance] ComonObj.instTensorUnit

/-- The antipode sends an actual group-like point to an actual group-like point. -/
instance antipodePoint_isComonHom (g : 𝟙_ C ⟶ A) [IsComonHom g] :
    IsComonHom (antipodePoint g) where
  hom_counit := by simp [antipodePoint, Category.assoc]
  hom_comul := by
    rw [antipodePoint, Category.assoc, HopfObj.antipode_comul,
      ← Category.assoc, IsComonHom.hom_comul]
    simp only [Category.assoc]
    rw [BraidedCategory.braiding_naturality_assoc]
    simp only [braiding_tensorUnit_left, Category.assoc, Iso.inv_hom_id_assoc]
    simp only [tensorHom_comp_tensorHom, antipodePoint, unitors_inv_equal]

variable [HasKernels C]

/-- The antipode descends to the reversed skew-primitive kernel. -/
def antipode (g h : 𝟙_ C ⟶ A) :
    object g h ⟶ object (antipodePoint h) (antipodePoint g) :=
  kernel.lift _ (ι g h ≫ 𝒮[A]) (by
    rw [Category.assoc, equation_antipode, ← Category.assoc]
    simp only [ι, kernel.condition, zero_comp])

/-- The descended antipode has the actual source antipode after inclusion. -/
@[reassoc (attr := simp)]
theorem antipode_ι (g h : 𝟙_ C ⟶ A) :
    antipode g h ≫ ι (antipodePoint h) (antipodePoint g) = ι g h ≫ 𝒮[A] :=
  kernel.lift_ι _ _ _

/-- The point difference acquires the sign dictated by the reversed points. -/
@[reassoc]
theorem difference_antipode (g h : 𝟙_ C ⟶ A) [IsComonHom g] [IsComonHom h] :
    difference g h ≫ antipode g h = -difference (antipodePoint h) (antipodePoint g) := by
  apply hom_ext (antipodePoint h) (antipodePoint g)
  rw [Category.assoc, antipode_ι, ← Category.assoc, difference_ι,
    Preadditive.sub_comp, Preadditive.neg_comp, difference_ι]
  simp only [antipodePoint]
  abel

/-- Antipode images of the points remain natural for native Hopf morphisms. -/
theorem antipodePoint_naturality (g : 𝟙_ C ⟶ A) (g' : 𝟙_ C ⟶ B)
    (f : A ⟶ B) [IsBimonHom f] (hg : g ≫ f = g') :
    antipodePoint g ≫ f = antipodePoint g' := by
  rw [antipodePoint, antipodePoint, Category.assoc, ← HopfObj.hom_antipode f,
    ← Category.assoc, hg]

/-- Native Hopf morphisms intertwine the descended skew antipodes. -/
@[reassoc]
theorem antipode_naturality (g h : 𝟙_ C ⟶ A) (g' h' : 𝟙_ C ⟶ B)
    (f : A ⟶ B) [IsBimonHom f] (hg : g ≫ f = g') (hh : h ≫ f = h') :
    map g h g' h' f hg hh ≫ antipode g' h' =
      antipode g h ≫
        map (antipodePoint h) (antipodePoint g) (antipodePoint h') (antipodePoint g') f
          (antipodePoint_naturality h h' f hh) (antipodePoint_naturality g g' f hg) := by
  apply hom_ext (antipodePoint h') (antipodePoint g')
  rw [Category.assoc, antipode_ι, ← Category.assoc, map_ι,
    Category.assoc, map_ι, ← Category.assoc, antipode_ι]
  simpa only [Category.assoc] using
    congrArg (fun k : A ⟶ B => ι g h ≫ k) (HopfObj.hom_antipode f)

variable [HasCokernels C]

/-- The proved sign on the point difference gives an antipode on normalized classes. -/
def normalizedAntipode (g h : 𝟙_ C ⟶ A) [IsComonHom g] [IsComonHom h] :
    normalized g h ⟶ normalized (antipodePoint h) (antipodePoint g) :=
  cokernel.map (difference g h) (difference (antipodePoint h) (antipodePoint g))
    (-𝟙 (𝟙_ C)) (antipode g h) (by
      simpa only [Preadditive.neg_comp, Category.id_comp] using difference_antipode g h)

/-- Normalized antipode descent retains the actual skew-kernel antipode. -/
@[reassoc (attr := simp)]
theorem π_normalizedAntipode (g h : 𝟙_ C ⟶ A) [IsComonHom g] [IsComonHom h] :
    π g h ≫ normalizedAntipode g h =
      antipode g h ≫ π (antipodePoint h) (antipodePoint g) := cokernel.π_desc _ _ _

end CategoryTheory.ComonObj.SkewPrimitives
