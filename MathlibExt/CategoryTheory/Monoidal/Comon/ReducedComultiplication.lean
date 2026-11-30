/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Monoidal.Comon.Reduction

/-!
# Reduced comultiplication of a coaugmented comonoid

The counit kernel inherits the noncounital coproduct obtained by including in
the original comonoid, applying its coproduct, and projecting both tensor factors
to the counit kernel. The complement projection intertwines the two coproducts.
Its epimorphism and the native tensor associator give reduced coassociativity.
No flatness or tensor preservation of kernels is used.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped ComonObj

universe u v

namespace CategoryTheory.ComonObj.Reduction

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [MonoidalCategory C] [MonoidalPreadditive C] [HasKernels C]

attribute [local instance] ComonObj.instTensorUnit

variable (X : C) [ComonObj X] (η : 𝟙_ C ⟶ X) [IsComonHom η]

/-- The reduced coproduct includes the counit kernel in the comonoid and
projects both factors of its coproduct back to that kernel. -/
def comul : reduced X ⟶ reduced X ⊗ reduced X :=
  inclusion X ≫ Δ[X] ≫ (projection X η ⊗ₘ projection X η)

/-- The coaugmentation's coproduct is killed by projecting both factors to the
reduction, because the actual coaugmentation is group-like and its projection is zero. -/
theorem coaugmentation_comul_projected :
    η ≫ Δ[X] ≫ (projection X η ⊗ₘ projection X η) = 0 := by
  rw [grouplike_assoc, tensorHom_comp_tensorHom, coaugmentation_projection,
    MonoidalPreadditive.zero_tensor, comp_zero]

/-- The complement projection intertwines the original and reduced coproducts.
This compatibility is derived from its kernel definition and the group-like unit. -/
@[reassoc]
theorem projection_comul :
    projection X η ≫ comul X η = Δ[X] ≫ (projection X η ⊗ₘ projection X η) := by
  rw [comul, projection_inclusion_assoc, Preadditive.sub_comp, Category.id_comp]
  simp only [Category.assoc]
  rw [coaugmentation_comul_projected, comp_zero, sub_zero]

/-- The reduced coproduct is coassociative. Precomposition by the split
epimorphism projection reduces the equation to the original comonoid axiom
and the native tensor associator naturality. -/
theorem comul_assoc :
    comul X η ≫ reduced X ◁ comul X η =
      comul X η ≫ comul X η ▷ reduced X ≫
        (α_ (reduced X) (reduced X) (reduced X)).hom := by
  let _ : Epi (projection X η) := projection_epi X η
  apply (cancel_epi (projection X η)).mp
  rw [← id_tensorHom, ← tensorHom_id]
  change projection X η ≫ comul X η ≫ (𝟙 (reduced X) ⊗ₘ comul X η) =
    projection X η ≫ comul X η ≫ (comul X η ⊗ₘ 𝟙 (reduced X)) ≫
      (α_ (reduced X) (reduced X) (reduced X)).hom
  calc
    _ = Δ[X] ≫ (projection X η ⊗ₘ (projection X η ≫ comul X η)) := by
      rw [projection_comul_assoc, tensorHom_comp_tensorHom, Category.comp_id]
    _ = Δ[X] ≫ (projection X η ⊗ₘ
        (Δ[X] ≫ (projection X η ⊗ₘ projection X η))) := by rw [projection_comul]
    _ = Δ[X] ≫ (𝟙 X ⊗ₘ Δ[X]) ≫
        (projection X η ⊗ₘ (projection X η ⊗ₘ projection X η)) := by
      rw [tensorHom_comp_tensorHom_assoc, Category.id_comp]
    _ = Δ[X] ≫ (Δ[X] ⊗ₘ 𝟙 X) ≫ (α_ X X X).hom ≫
        (projection X η ⊗ₘ (projection X η ⊗ₘ projection X η)) := by
      rw [id_tensorHom, tensorHom_id, ComonObj.comul_assoc_assoc]
    _ = Δ[X] ≫ (Δ[X] ⊗ₘ 𝟙 X) ≫
        ((projection X η ⊗ₘ projection X η) ⊗ₘ projection X η) ≫
          (α_ (reduced X) (reduced X) (reduced X)).hom := by
      rw [← associator_naturality]
    _ = Δ[X] ≫ ((Δ[X] ≫ (projection X η ⊗ₘ projection X η)) ⊗ₘ
        projection X η) ≫ (α_ (reduced X) (reduced X) (reduced X)).hom := by
      rw [tensorHom_comp_tensorHom_assoc, Category.id_comp]
    _ = Δ[X] ≫ ((projection X η ≫ comul X η) ⊗ₘ projection X η) ≫
        (α_ (reduced X) (reduced X) (reduced X)).hom := by rw [projection_comul]
    _ = projection X η ≫ comul X η ≫ (comul X η ⊗ₘ 𝟙 (reduced X)) ≫
        (α_ (reduced X) (reduced X) (reduced X)).hom := by
      rw [projection_comul_assoc, tensorHom_comp_tensorHom_assoc, Category.comp_id]

end CategoryTheory.ComonObj.Reduction
