/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua, Codex
module

import MathlibExt.AlgebraicTopology.SymmetricSpectrumLevelEvaluation
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-! # Tests for level evaluation and free boundary attachments -/

set_option autoImplicit false

noncomputable section

open CategoryTheory Limits MathlibExt.SpectraSource Simplicial
open MathlibExt.SpectraSource.SymmetricSpectrum.LevelEvaluation

example : HasPushouts SymmetricSpectrum := inferInstance

example (k : ℕ) : PreservesColimitsOfShape WalkingSpan (SymmetricSpectrum.evaluation k) :=
  inferInstance

/-- Two cells with distinct free levels and boundary dimensions. -/
private def lvl (b : Bool) : ℕ := if b then 1 else 2
private def dim (b : Bool) : ℕ := if b then 2 else 1

private abbrev sources (b : Bool) : SymmetricSpectrum :=
  (PointedSSet.addBasepoint ⋙ SymmetricSpectrum.free (lvl b)).obj
    ((SSet.boundary (dim b) : (Δ[dim b] : SSet.{0}).Subcomplex) : SSet.{0})

private abbrev targets (b : Bool) : SymmetricSpectrum :=
  (PointedSSet.addBasepoint ⋙ SymmetricSpectrum.free (lvl b)).obj (Δ[dim b] : SSet.{0})

private abbrev batch : (∐ sources) ⟶ ∐ targets :=
  Limits.Sigma.map fun b =>
    (PointedSSet.addBasepoint ⋙ SymmetricSpectrum.free (lvl b)).map (SSet.boundary (dim b)).ι

/-- The stock coproduct comparison is invertible on the chosen level-3 boundary cofan. -/
example : IsIso (sigmaComparison (SymmetricSpectrum.evaluation 3) sources) := inferInstance

/-- The inverse of the stock isomorphism takes each wedge injection to its evaluated injection. -/
example (b : Bool) :
    Sigma.ι (fun a => (SymmetricSpectrum.evaluation 3).obj (sources a)) b ≫
        (PreservesCoproduct.iso (SymmetricSpectrum.evaluation 3) sources).inv =
      (SymmetricSpectrum.evaluation 3).map (Sigma.ι sources b) := by
  rw [PreservesCoproduct.inv_hom]
  exact ι_comp_sigmaComparison (SymmetricSpectrum.evaluation 3) sources b

/-- Both attaching maps and both pushout legs are evaluated with the original labels. -/
example {B : SymmetricSpectrum} (g : (∐ sources) ⟶ B) :
    IsPushout ((SymmetricSpectrum.evaluation 3).map g)
      ((SymmetricSpectrum.evaluation 3).map batch)
      ((SymmetricSpectrum.evaluation 3).map (pushout.inl g batch))
      ((SymmetricSpectrum.evaluation 3).map (pushout.inr g batch)) :=
  (SymmetricSpectrum.evaluation 3).map_isPushout (IsPushout.of_hasPushout g batch)

#print axioms symmetricSpectrum_hasColimitsOfSize
#print axioms SymmetricSpectrum.evaluation_preservesColimits
