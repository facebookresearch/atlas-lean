/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Monoidal.LocalSkewPrimitiveComparison

/-!
# Group-like points in native local images

The actual lax unit comparison transports a source group-like point to a
group-like point of the constructed image. Its counit and coproduct laws
are proved by cancellation against the actual unit and tensor comparisons.
The skew-primitive comparison therefore carries the canonical difference
of points to the actual target difference.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open Functor.LaxMonoidal
open scoped ComonObj

universe uC vC uD vD

namespace CategoryTheory.Bimon.LocalImage

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  [MonoidalCategory C] [BraidedCategory C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  [MonoidalCategory D] [BraidedCategory D]
  (F : C ⥤ D) [F.Additive] [F.LaxMonoidal] [F.LaxBraided] [IsIso (ε F)]

@[reassoc]
private theorem unit_comul_tensorator :
    (λ_ (𝟙_ D)).inv ≫ (ε F ⊗ₘ ε F) ≫ μ F (𝟙_ C) (𝟙_ C) =
      ε F ≫ F.map (λ_ (𝟙_ C)).inv := by
  rw [tensorHom_def', Category.assoc,
    ← leftUnitor_inv_naturality_assoc, left_unitality_inv]

attribute [local instance] ComonObj.instTensorUnit

variable (A : Bimon C) [IsIso (μ F A.X.X A.X.X)]
  [IsIso (μ F A.X.X (A.X.X ⊗ A.X.X))]

/-- Actual group-like source points have counit one after local image transport. -/
theorem skewPoint_counit (g : 𝟙_ C ⟶ A.X.X) [IsComonHom g] :
    skewPoint F g ≫ ComonObj.counit (X := (object F A).X.X) = 𝟙 (𝟙_ D) := by
  apply (cancel_mono (ε F)).mp
  rw [skewPoint, Category.assoc, Category.assoc,
    object_counit_unitMap F A, ← F.map_comp]
  simp

/-- Actual group-like source points have the group-like coproduct after local transport. -/
theorem skewPoint_comul (g : 𝟙_ C ⟶ A.X.X) [IsComonHom g] :
    skewPoint F g ≫ ComonObj.comul (X := (object F A).X.X) =
      (λ_ (𝟙_ D)).inv ≫ (skewPoint F g ⊗ₘ skewPoint F g) := by
  apply (cancel_mono (μ F A.X.X A.X.X)).mp
  simp only [skewPoint, Category.assoc]
  rw [object_comul_tensorator F A, ← F.map_comp_assoc,
    IsComonHom.hom_comul, F.map_comp]
  rw [← tensorHom_comp_tensorHom, Category.assoc, μ_natural,
    unit_comul_tensorator_assoc]
  rfl

/-- Group-like preservation is constructed from the actual local image laws. -/
instance skewPoint_isComonHom (g : 𝟙_ C ⟶ A.X.X) [IsComonHom g] :
    IsComonHom (show 𝟙_ D ⟶ (object F A).X.X from skewPoint F g) where
  hom_counit := skewPoint_counit F A g
  hom_comul := skewPoint_comul F A g

variable [HasKernels C] [HasKernels D]

/-- The local skew comparison carries the source point difference to the
actual target difference, with the native unit comparison in the source leg. -/
@[reassoc]
theorem skewComparison_difference (g h : 𝟙_ C ⟶ A.X.X)
    [IsComonHom g] [IsComonHom h] :
    ε F ≫ F.map (ComonObj.SkewPrimitives.difference g h) ≫ skewComparison F A g h =
      ComonObj.SkewPrimitives.difference
        (show 𝟙_ D ⟶ (object F A).X.X from skewPoint F g)
        (show 𝟙_ D ⟶ (object F A).X.X from skewPoint F h) := by
  apply ComonObj.SkewPrimitives.hom_ext
    (show 𝟙_ D ⟶ (object F A).X.X from skewPoint F g)
    (show 𝟙_ D ⟶ (object F A).X.X from skewPoint F h)
  rw [Category.assoc, Category.assoc, skewComparison_ι,
    ← F.map_comp, ComonObj.SkewPrimitives.difference_ι,
    ComonObj.SkewPrimitives.difference_ι, Functor.map_sub, Preadditive.comp_sub]
  rfl

end CategoryTheory.Bimon.LocalImage
