/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Monoidal.Comon_
public import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Coalgebras from locally invertible tensor comparisons

A lax monoidal functor has a tensor comparison in the direction
`F X ⊗ F Y → F (X ⊗ Y)`. For a comonoid `X`, inversion of the
unit comparison and the tensor-square comparison defines its image
counit and coproduct. The comonoid laws follow from the source laws
and lax coherence. Coassociativity needs invertibility of one triple
comparison as well; no comonoid structure on `F X` is assumed.

These local hypotheses allow homology Künneth comparisons to receive
a particular chain coalgebra without assuming that homology is strong
monoidal on every complex.
-/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal

universe uC vC uD vD

namespace CategoryTheory.ComonObj.LaxImage

variable {C : Type uC} [Category.{vC} C] [MonoidalCategory C]
  {D : Type uD} [Category.{vD} D] [MonoidalCategory D]
  (F : C ⥤ D) [F.LaxMonoidal]

section Unit

variable [IsIso (ε F)]

/-- Inverting the unit comparison gives the left unitor comparison. -/
theorem inverse_unit_left (X : C) :
    (inv (ε F) ⊗ₘ 𝟙 (F.obj X)) ≫ (λ_ (F.obj X)).hom =
      μ F (𝟙_ C) X ≫ F.map (λ_ X).hom := by
  apply (cancel_epi (ε F ⊗ₘ 𝟙 (F.obj X))).mp
  rw [← Category.assoc, tensorHom_comp_tensorHom]
  simp only [IsIso.hom_inv_id, Category.id_comp, id_tensorHom_id]
  simpa only [tensorHom_id] using left_unitality F X

/-- Inverting the unit comparison gives the right unitor comparison. -/
theorem inverse_unit_right (X : C) :
    (𝟙 (F.obj X) ⊗ₘ inv (ε F)) ≫ (ρ_ (F.obj X)).hom =
      μ F X (𝟙_ C) ≫ F.map (ρ_ X).hom := by
  apply (cancel_epi (𝟙 (F.obj X) ⊗ₘ ε F)).mp
  rw [← Category.assoc, tensorHom_comp_tensorHom]
  simp only [IsIso.hom_inv_id, Category.id_comp, id_tensorHom_id]
  simpa only [id_tensorHom] using right_unitality F X

/-- The inverse unit comparison after the image of the original counit. -/
def counit (X : C) [ComonObj X] : F.obj X ⟶ 𝟙_ D :=
  F.map (ComonObj.counit (X := X)) ≫ inv (ε F)

/-- Composing the image counit with the original unit comparison recovers its source image. -/
@[reassoc (attr := simp)] theorem counit_unitMap (X : C) [ComonObj X] :
    counit F X ≫ ε F = F.map (ComonObj.counit (X := X)) := by
  simp only [counit, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

end Unit

section TensorSquare

variable (X : C) [ComonObj X] [IsIso (μ F X X)]

/-- The image of the source coproduct followed by the inverse Künneth comparison. -/
def comul : F.obj X ⟶ F.obj X ⊗ F.obj X :=
  F.map (ComonObj.comul (X := X)) ≫ inv (μ F X X)

/-- The image coproduct is characterized by its actual tensor comparison. -/
@[reassoc (attr := simp)] theorem comul_tensorator :
    comul F X ≫ μ F X X = F.map (ComonObj.comul (X := X)) := by
  simp only [comul, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

variable [IsIso (ε F)]

/-- The left counit law is derived from the source counit law and lax naturality. -/
theorem counit_comul : comul F X ≫ (counit F X ⊗ₘ 𝟙 (F.obj X)) = (λ_ (F.obj X)).inv := by
  apply (cancel_mono (λ_ (F.obj X)).hom).mp
  calc
    _ = comul F X ≫ (F.map (ComonObj.counit (X := X)) ⊗ₘ 𝟙 (F.obj X)) ≫
        μ F (𝟙_ C) X ≫ F.map (λ_ X).hom := by
      simp only [counit, ← tensorHom_comp_tensorHom, Category.comp_id, Category.assoc]
      rw [inverse_unit_left]
    _ = comul F X ≫ μ F X X ≫
        F.map (ComonObj.counit (X := X) ⊗ₘ 𝟙 X) ≫ F.map (λ_ X).hom := by
      rw [← F.map_id X, μ_natural]
    _ = 𝟙 (F.obj X) := by
      rw [comul_tensorator_assoc, ← F.map_comp, ← F.map_comp,
        ComonObj.counit_comul_assoc, Iso.inv_hom_id, F.map_id]
    _ = _ := (Iso.inv_hom_id (λ_ (F.obj X))).symm

/-- The right counit law is derived from the source law with the same local comparisons. -/
theorem comul_counit : comul F X ≫ (𝟙 (F.obj X) ⊗ₘ counit F X) = (ρ_ (F.obj X)).inv := by
  apply (cancel_mono (ρ_ (F.obj X)).hom).mp
  calc
    _ = comul F X ≫ (𝟙 (F.obj X) ⊗ₘ F.map (ComonObj.counit (X := X))) ≫
        μ F X (𝟙_ C) ≫ F.map (ρ_ X).hom := by
      simp only [counit, ← tensorHom_comp_tensorHom, Category.comp_id, Category.assoc]
      rw [inverse_unit_right]
    _ = comul F X ≫ μ F X X ≫
        F.map (𝟙 X ⊗ₘ ComonObj.counit (X := X)) ≫ F.map (ρ_ X).hom := by
      rw [← F.map_id X, μ_natural]
    _ = 𝟙 (F.obj X) := by
      rw [comul_tensorator_assoc, ← F.map_comp, ← F.map_comp,
        ComonObj.comul_counit_assoc, Iso.inv_hom_id, F.map_id]
    _ = _ := (Iso.inv_hom_id (ρ_ (F.obj X))).symm

variable [IsIso (μ F X (X ⊗ X))]

/-- The right-associated triple tensor comparison detects equality of triple coproducts. -/
def tripleComparison : F.obj X ⊗ (F.obj X ⊗ F.obj X) ⟶ F.obj (X ⊗ (X ⊗ X)) :=
  (𝟙 (F.obj X) ⊗ₘ μ F X X) ≫ μ F X (X ⊗ X)

instance tripleComparison_isIso : IsIso (tripleComparison F X) := by
  dsimp [tripleComparison]
  infer_instance

/-- The left-associated image coproduct becomes the original triple coproduct under comparison. -/
theorem left_triple_comparison :
    comul F X ≫ (comul F X ⊗ₘ 𝟙 (F.obj X)) ≫
        (α_ (F.obj X) (F.obj X) (F.obj X)).hom ≫ tripleComparison F X =
      F.map (ComonObj.comul (X := X) ≫ (ComonObj.comul (X := X) ⊗ₘ 𝟙 X) ≫
        (α_ X X X).hom) := by
  dsimp [tripleComparison]
  rw [id_tensorHom, ← Functor.LaxMonoidal.associativity, ← tensorHom_id]
  simp only [comul, ← tensorHom_comp_tensorHom, Category.comp_id, Category.assoc,
    IsIso.inv_hom_id, id_tensorHom_id, Category.id_comp]
  rw [← F.map_id X, μ_natural]
  simp only [Category.assoc, IsIso.inv_hom_id_assoc]
  simp only [F.map_comp, Category.assoc]

/-- The right-associated image coproduct becomes the source right triple under comparison. -/
theorem right_triple_comparison :
    comul F X ≫ (𝟙 (F.obj X) ⊗ₘ comul F X) ≫ tripleComparison F X =
      F.map (ComonObj.comul (X := X) ≫ (𝟙 X ⊗ₘ ComonObj.comul (X := X))) := by
  dsimp [tripleComparison]
  simp only [comul, ← tensorHom_comp_tensorHom, Category.comp_id, Category.assoc,
    IsIso.inv_hom_id, id_tensorHom_id, Category.id_comp]
  rw [← F.map_id X, μ_natural]
  simp only [Category.assoc, IsIso.inv_hom_id_assoc, F.map_comp]

/-- Coassociativity is derived by cancelling the locally invertible triple comparison. -/
theorem comul_assoc :
    comul F X ≫ (comul F X ⊗ₘ 𝟙 (F.obj X)) ≫
        (α_ (F.obj X) (F.obj X) (F.obj X)).hom =
      comul F X ≫ (𝟙 (F.obj X) ⊗ₘ comul F X) := by
  apply (cancel_mono (tripleComparison F X)).mp
  calc
    _ = F.map (ComonObj.comul (X := X) ≫ (ComonObj.comul (X := X) ⊗ₘ 𝟙 X) ≫
        (α_ X X X).hom) := by simpa only [Category.assoc] using left_triple_comparison F X
    _ = F.map (ComonObj.comul (X := X) ≫ (𝟙 X ⊗ₘ ComonObj.comul (X := X))) := by
      congr 1
      simpa only [tensorHom_id, id_tensorHom] using ComonObj.comul_assoc X
    _ = _ := by simpa only [Category.assoc] using (right_triple_comparison F X).symm

/-- The actual local Künneth comparisons construct a comonoid on the image carrier. -/
def comonObj : ComonObj (F.obj X) where
  counit := counit F X
  comul := comul F X
  counit_comul := by simpa only [tensorHom_id] using counit_comul F X
  comul_counit := by simpa only [id_tensorHom] using comul_counit F X
  comul_assoc := by simpa only [tensorHom_id, id_tensorHom] using comul_assoc F X

/-- The locally constructed image coalgebra, bundled in the native comonoid category. -/
def coalgebra : Comon D := { X := F.obj X, comon := comonObj F X }

end TensorSquare

end CategoryTheory.ComonObj.LaxImage
