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

/-! # Tests: level injections of two free boundary cells at level 3 -/

set_option autoImplicit false

noncomputable section

open CategoryTheory Limits MonoidalCategory MathlibExt.SpectraSource Simplicial
open MathlibExt.SpectraSource.SymmetricSpectrum.LevelEvaluation

/-- The two checked labels `(1, 2)` and `(2, 1)`. -/
def lvl : Bool → ℕ := fun b => if b then 1 else 2
def dim : Bool → ℕ := fun b => if b then 2 else 1

example : lvl true = 1 ∧ dim true = 2 ∧ lvl false = 2 ∧ dim false = 1 := ⟨rfl, rfl, rfl, rfl⟩

/-- Level `3` of the literal source and target cofans are wedges: colimit cocones of pointed
simplicial sets. -/
example : IsColimit ((SymmetricSpectrum.evaluation 3).mapCocone
    (Cofan.mk (∐ fun b => boundarySource (lvl b) (dim b))
      (Sigma.ι fun b => boundarySource (lvl b) (dim b)))) :=
  isColimitOfPreserves (SymmetricSpectrum.evaluation 3)
    (coproductIsCoproduct fun b => boundarySource (lvl b) (dim b))

example : IsColimit ((SymmetricSpectrum.evaluation 3).mapCocone
    (Cofan.mk (∐ fun b => boundaryTarget (lvl b) (dim b))
      (Sigma.ι fun b => boundaryTarget (lvl b) (dim b)))) :=
  isColimitOfPreserves (SymmetricSpectrum.evaluation 3)
    (coproductIsCoproduct fun b => boundaryTarget (lvl b) (dim b))

/-- Both original injections at level `3` against the coproduct map, for the labels
`true ↦ (1, 2)` and `false ↦ (2, 1)` (statements inferred from `level_sigma_ι_map`). -/
example := level_sigma_ι_map lvl dim true 3
example := level_sigma_ι_map lvl dim false 3

/-- The structure map `σ₃ : S¹ ∧ X₃ ⟶ X₄` commutes with both original injections into the
coproduct. -/
example (b : Bool) :
    (boundarySource (lvl b) (dim b)).smashPowStructureMap 3 ≫
        (Sigma.ι (fun b => boundarySource (lvl b) (dim b)) b).hom.natTrans.app
          (FiniteBijection.mk (1 + 3)) =
      PointedSSet.circle ◁ (Sigma.ι (fun b => boundarySource (lvl b) (dim b)) b).hom.natTrans.app
          (FiniteBijection.mk 3) ≫
        (∐ fun b => boundarySource (lvl b) (dim b)).smashPowStructureMap 3 :=
  CategoryTheory.Mod.smashPowStructureMap_hom _ 3

#print axioms isColimitOfPreserves
#print axioms level_sigma_ι_map
