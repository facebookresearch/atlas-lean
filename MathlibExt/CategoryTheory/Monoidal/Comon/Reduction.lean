/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Monoidal.Comon_
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels

/-!
# The split reduction of a coaugmented comonoid

An actual morphism from the standard unit comonoid supplies a section of the
counit and preserves the unit coproduct. The counit kernel therefore has a
canonical split inclusion and complement projection. Tensor products of the
inclusion remain split monic without flatness or tensor preservation of kernels.
The category object and morphism universes are independent.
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

variable (X : C) [ComonObj X]

/-- The reduced carrier is the native kernel of the counit. -/
abbrev reduced : C := kernel ε[X]

/-- The reduced inclusion is the actual counit-kernel inclusion. -/
abbrev inclusion : reduced X ⟶ X := kernel.ι ε[X]

/-- The reduced inclusion is killed by the counit. -/
@[reassoc (attr := simp)]
theorem inclusion_counit : inclusion X ≫ ε[X] = 0 := kernel.condition ε[X]

variable (η : 𝟙_ C ⟶ X) [IsComonHom η]

/-- A coaugmentation from the standard unit comonoid is a section of the counit. -/
@[reassoc]
theorem section_counit : η ≫ ε[X] = 𝟙 (𝟙_ C) :=
  IsComonHom.hom_counit η

/-- The actual coaugmentation preserves the standard group-like unit coproduct. -/
@[reassoc]
theorem grouplike : η ≫ Δ[X] = (λ_ (𝟙_ C)).inv ≫ (η ⊗ₘ η) :=
  IsComonHom.hom_comul η

/-- The complement projection is the native kernel descent of id minus the
counit followed by the coaugmentation. Its factorization uses the earned section law. -/
def projection : X ⟶ reduced X :=
  kernel.lift ε[X] (𝟙 X - ε[X] ≫ η) (by
    rw [Preadditive.sub_comp, Category.id_comp, Category.assoc,
      section_counit X η, Category.comp_id, sub_self])

/-- Projection followed by reduced inclusion is the canonical complement id−εη. -/
@[reassoc (attr := simp)]
theorem projection_inclusion : projection X η ≫ inclusion X = 𝟙 X - ε[X] ≫ η :=
  kernel.lift_ι _ _ _

/-- The reduced inclusion and projection form an actual split retraction. -/
@[reassoc (attr := simp)]
theorem inclusion_projection : inclusion X ≫ projection X η = 𝟙 (reduced X) := by
  apply (cancel_mono (inclusion X)).mp
  rw [Category.assoc, projection_inclusion, Preadditive.comp_sub, Category.comp_id,
    ← Category.assoc, inclusion_counit, zero_comp, sub_zero, Category.id_comp]

/-- The complement projection kills the coaugmentation. -/
@[reassoc (attr := simp)]
theorem coaugmentation_projection : η ≫ projection X η = 0 := by
  apply (cancel_mono (inclusion X)).mp
  rw [Category.assoc, projection_inclusion, Preadditive.comp_sub, Category.comp_id,
    ← Category.assoc, section_counit X η, Category.id_comp, sub_self, zero_comp]

/-- The coaugmentation projection and reduced projection decompose the identity. -/
theorem identity_decomposition : ε[X] ≫ η + projection X η ≫ inclusion X = 𝟙 X := by
  rw [projection_inclusion]
  exact (add_comm _ _).trans (sub_add_cancel _ _)

/-- Tensoring the split reduced inclusion twice retains its explicit retraction. -/
theorem tensor_retraction :
    (inclusion X ⊗ₘ inclusion X) ≫ (projection X η ⊗ₘ projection X η) =
      𝟙 (reduced X ⊗ reduced X) := by
  rw [tensorHom_comp_tensorHom, inclusion_projection, tensorHom_id]
  exact id_whiskerRight _ _

/-- The tensor reduced inclusion is monic because of its actual tensor retraction,
without any tensor-flatness or kernel-preservation assumption. -/
theorem tensor_inclusion_mono (η : 𝟙_ C ⟶ X) [IsComonHom η] :
    Mono (inclusion X ⊗ₘ inclusion X) := by
  refine ⟨fun {Y} a b h => ?_⟩
  have hp := congrArg (fun t => t ≫ (projection X η ⊗ₘ projection X η)) h
  simpa only [Category.assoc, tensor_retraction, Category.comp_id] using hp

/-- The reduced projection is epimorphic because its actual section is the
reduced inclusion. This uses only the derived split-retraction equation. -/
theorem projection_epi : Epi (projection X η) := by
  refine ⟨fun {Y} a b h => ?_⟩
  have hj := congrArg (fun t => inclusion X ≫ t) h
  simpa only [← Category.assoc, inclusion_projection, Category.id_comp] using hj

end CategoryTheory.ComonObj.Reduction
