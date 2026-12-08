/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Monoidal.LocalCoalgebraSkewComparison
public import MathlibExt.CategoryTheory.Monoidal.LocalSkewPrimitiveNatTrans

/-!
# Points and noninvertible components of local coalgebra images

Actual local comparisons transport group-like points and their coalgebra
laws. A monoidal natural transformation gives a native comonoid component
even when that transformation is not invertible. The component preserves
the actual transported points, with all output laws proved by cancellation.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open Functor.LaxMonoidal
open scoped ComonObj

universe uC vC uD vD

namespace CategoryTheory.ComonObj.LaxImage

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [MonoidalCategory C]
  {D : Type uD} [Category.{vD} D] [Preadditive D] [MonoidalCategory D]
  (F : C ⥤ D) [F.Additive] [F.LaxMonoidal] [IsIso (ε F)]

@[reassoc]
private theorem unit_comul_tensorator :
    (λ_ (𝟙_ D)).inv ≫ (ε F ⊗ₘ ε F) ≫ μ F (𝟙_ C) (𝟙_ C) =
      ε F ≫ F.map (λ_ (𝟙_ C)).inv := by
  rw [tensorHom_def', Category.assoc,
    ← leftUnitor_inv_naturality_assoc, left_unitality_inv]

attribute [local instance] ComonObj.instTensorUnit

variable (X : C) [ComonObj X] [IsIso (μ F X X)] [IsIso (μ F X (X ⊗ X))]

/-- The actual image point has counit one. -/
theorem point_counit (g : 𝟙_ C ⟶ X) [IsComonHom g] :
    Bimon.LocalImage.skewPoint F g ≫ ComonObj.counit (X := (coalgebra F X).X) = 𝟙 (𝟙_ D) := by
  apply (cancel_mono (ε F)).mp
  rw [Bimon.LocalImage.skewPoint, Category.assoc, Category.assoc,
    counit_unitMap F X, ← F.map_comp]
  simp

/-- The actual image point has the group-like coproduct. -/
theorem point_comul (g : 𝟙_ C ⟶ X) [IsComonHom g] :
    Bimon.LocalImage.skewPoint F g ≫ ComonObj.comul (X := (coalgebra F X).X) =
      (λ_ (𝟙_ D)).inv ≫
        (Bimon.LocalImage.skewPoint F g ⊗ₘ Bimon.LocalImage.skewPoint F g) := by
  apply (cancel_mono (μ F X X)).mp
  simp only [Bimon.LocalImage.skewPoint, Category.assoc]
  rw [comul_tensorator F X, ← F.map_comp_assoc, IsComonHom.hom_comul, F.map_comp]
  rw [← tensorHom_comp_tensorHom, Category.assoc, μ_natural, unit_comul_tensorator_assoc]
  rfl

/-- Group-like preservation is derived for the native general comonoid image. -/
instance point_isComonHom (g : 𝟙_ C ⟶ X) [IsComonHom g] :
    IsComonHom (show 𝟙_ D ⟶ (coalgebra F X).X from Bimon.LocalImage.skewPoint F g) where
  hom_counit := point_counit F X g
  hom_comul := point_comul F X g

variable (G : C ⥤ D) [G.Additive] [G.LaxMonoidal] [IsIso (ε G)]
  (τ : F ⟶ G) [NatTrans.IsMonoidal τ]
  [IsIso (μ G X X)] [IsIso (μ G X (X ⊗ X))]

/-- A possibly noninvertible monoidal component preserves the constructed counits. -/
theorem component_counit : τ.app X ≫ counit G X = counit F X := by
  apply (cancel_mono (ε G)).mp
  rw [Category.assoc, counit_unitMap,
    ← NatTrans.IsMonoidal.unit (τ := τ), ← Category.assoc, counit_unitMap]
  exact (τ.naturality (ComonObj.counit (X := X))).symm

/-- The same component preserves the constructed coproducts. -/
theorem component_comul : τ.app X ≫ comul G X =
    comul F X ≫ (τ.app X ⊗ₘ τ.app X) := by
  apply (cancel_mono (μ G X X)).mp
  rw [Category.assoc, comul_tensorator,
    ← NatTrans.IsMonoidal.tensor (τ := τ), ← Category.assoc, comul_tensorator]
  exact (τ.naturality (ComonObj.comul (X := X))).symm

/-- The proved counit and coproduct laws construct the actual native comonoid component. -/
def component : coalgebra F X ⟶ coalgebra G X :=
  Comon.Hom.mk' (τ.app X) (component_counit F X G τ) (component_comul F X G τ)

/-- The constructed component has the original natural-transformation component as carrier map. -/
@[simp] theorem component_hom : (component F X G τ).hom = τ.app X := rfl

/-- The component carries each actual transported point to the actual target point. -/
theorem component_point (g : 𝟙_ C ⟶ X) :
    Bimon.LocalImage.skewPoint F g ≫ (component F X G τ).hom =
      Bimon.LocalImage.skewPoint G g := Bimon.LocalImage.skewPoint_component F G τ g

/-- Carrier invertibility is reflected by the native comonoid forgetful functor. -/
theorem component_isIso [IsIso (τ.app X)] : IsIso (component F X G τ) := by
  letI : IsIso ((Comon.forget D).map (component F X G τ)) := by
    change IsIso (τ.app X)
    infer_instance
  exact isIso_of_reflects_iso (component F X G τ) (Comon.forget D)

end CategoryTheory.ComonObj.LaxImage
