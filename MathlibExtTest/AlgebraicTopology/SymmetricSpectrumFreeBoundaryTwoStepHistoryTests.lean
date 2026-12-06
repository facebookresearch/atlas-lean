/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua, Codex
module

public import MathlibExt.AlgebraicTopology.SymmetricSpectrumFreeBoundaryLevelReadback
public import MathlibExt.AlgebraicTopology.SpectraSource.AlgebraicTopology.Spectra.StructureMap

/-! # Tests: a two-successor history of free boundary attachments at level 3 -/

set_option autoImplicit false

noncomputable section

open CategoryTheory Limits MonoidalCategory MathlibExt.SpectraSource Simplicial
open MathlibExt.SpectraSource.SymmetricSpectrum.LevelEvaluation

attribute [local instance] symmetricSpectrum_hasColimitsOfSize

/-- Batch `1`: `true ↦ (1, 2)`, `false ↦ (2, 1)`. Batch `2`: `true ↦ (1, 1)`, `false ↦ (3, 2)`. -/
def lvl₁ : Bool → ℕ := fun b => if b then 1 else 2
def dim₁ : Bool → ℕ := fun b => if b then 2 else 1
def lvl₂ : Bool → ℕ := fun b => if b then 1 else 3
def dim₂ : Bool → ℕ := fun b => if b then 1 else 2

example : lvl₁ true = 1 ∧ dim₁ true = 2 ∧ lvl₁ false = 2 ∧ dim₁ false = 1 ∧
    lvl₂ true = 1 ∧ dim₂ true = 1 ∧ lvl₂ false = 3 ∧ dim₂ false = 2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

variable {X₀ : SymmetricSpectrum} (g₁ : (∐ fun b => boundarySource (lvl₁ b) (dim₁ b)) ⟶ X₀)
  (g₂ : (∐ fun b => boundarySource (lvl₂ b) (dim₂ b)) ⟶ stage₁ lvl₁ dim₁ g₁)

/-- The connecting stage map is the composite of both original left legs. -/
example : connecting lvl₁ dim₁ lvl₂ dim₂ g₁ g₂ =
    pushout.inl g₁ (batchMap lvl₁ dim₁) ≫ pushout.inl g₂ (batchMap lvl₂ dim₂) := rfl


/-- Both attaching squares stay pushouts at level `3` (the unchanged checked level pushout). -/
example := level_attachment_isPushout lvl₁ dim₁ g₁ 3
example := level_attachment_isPushout lvl₂ dim₂ g₂ 3

/-- The connecting map at level `3`. -/
example := level_connecting lvl₁ dim₁ lvl₂ dim₂ g₁ g₂ 3

/-- Each final cell leg after evaluation at level `3`: both cells of batch `2` and both cells of
batch `1`. -/
example := level_cellLeg₂_eq lvl₁ dim₁ lvl₂ dim₂ g₁ g₂ true 3
example := level_cellLeg₂_eq lvl₁ dim₁ lvl₂ dim₂ g₁ g₂ false 3
example := level_cellLeg₁_eq lvl₁ dim₁ lvl₂ dim₂ g₁ g₂ true 3
example := level_cellLeg₁_eq lvl₁ dim₁ lvl₂ dim₂ g₁ g₂ false 3

/-- Both original left legs commute with the structure map `σ₃`. -/
example := CategoryTheory.Mod.smashPowStructureMap_hom (pushout.inl g₁ (batchMap lvl₁ dim₁)) 3
example := CategoryTheory.Mod.smashPowStructureMap_hom (pushout.inl g₂ (batchMap lvl₂ dim₂)) 3

#print axioms level_cellLeg₁_eq
#print axioms level_cellLeg₂_eq
