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

/-! # Tests: the chosen attachment of two free boundary cells at level 3 -/

set_option autoImplicit false

noncomputable section

open CategoryTheory Limits MonoidalCategory MathlibExt.SpectraSource Simplicial
open MathlibExt.SpectraSource.SymmetricSpectrum.LevelEvaluation

attribute [local instance] symmetricSpectrum_hasColimitsOfSize

/-- The two labels `true ↦ (1, 2)` and `false ↦ (2, 1)`. -/
def lvl : Bool → ℕ := fun b => if b then 1 else 2
def dim : Bool → ℕ := fun b => if b then 2 else 1

example : lvl true = 1 ∧ dim true = 2 ∧ lvl false = 2 ∧ dim false = 1 := ⟨rfl, rfl, rfl, rfl⟩

/-- The coproduct map of the two cells. -/
abbrev φ :
    (∐ fun b => boundarySource (lvl b) (dim b)) ⟶ ∐ fun b => boundaryTarget (lvl b) (dim b) :=
  Limits.Sigma.map fun b => freeBoundaryGenerator (lvl b) (dim b)

variable {B : SymmetricSpectrum} (g : (∐ fun b => boundarySource (lvl b) (dim b)) ⟶ B)

/-- Level `3` of the chosen pushout along `g` is a pushout with both legs (statement inferred from
the producer). -/
example := level_attachment_isPushout lvl dim g 3

/-- Both original pushout legs and their commuting square, before evaluation. -/
example : g ≫ pushout.inl g φ = φ ≫ pushout.inr g φ := pushout.condition

/-- Structural naturality of both legs at level `3`: `σ₃` commutes with `pushout.inl` and with
`pushout.inr`. -/
example := CategoryTheory.Mod.smashPowStructureMap_hom (pushout.inl g φ) 3

example := CategoryTheory.Mod.smashPowStructureMap_hom (pushout.inr g φ) 3

#print axioms levelEvaluation_preservesColimits
#print axioms level_attachment_isPushout
