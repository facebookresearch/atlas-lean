/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua, Codex
module

public import MathlibExt.AlgebraicTopology.SymmetricSpectrumLevelEvaluation

/-! # Tests: level evaluation on the two-label fixture -/

set_option autoImplicit false

noncomputable section

open CategoryTheory Limits MathlibExt.SpectraSource Simplicial
open MathlibExt.SpectraSource.SymmetricSpectrum.LevelEvaluation

attribute [local instance] symmetricSpectrum_hasColimitsOfSize levelEvaluation_preservesColimits

/-- The two labels `true ↦ (1, 2)` and `false ↦ (2, 1)`. -/
def lvl : Bool → ℕ := fun b => if b then 1 else 2
def dim : Bool → ℕ := fun b => if b then 2 else 1

example : lvl true = 1 ∧ dim true = 2 ∧ lvl false = 2 ∧ dim false = 1 := ⟨rfl, rfl, rfl, rfl⟩

/-- The literal generator `F_n(∂Δ[m]₊ ⟶ Δ[m]₊)` and the coproduct map of the two cells. -/
abbrev gen (n m : ℕ) : boundarySource n m ⟶ boundaryTarget n m :=
  (PointedSSet.addBasepoint ⋙ SymmetricSpectrum.free n).map (SSet.boundary m).ι

abbrev φ :
    (∐ fun b => boundarySource (lvl b) (dim b)) ⟶ ∐ fun b => boundaryTarget (lvl b) (dim b) :=
  Limits.Sigma.map fun b => gen (lvl b) (dim b)

/-- Level `3` of the literal source and target cofans: level wedges. -/
example := levelCofan_isColimit (fun b => boundarySource (lvl b) (dim b)) 3
example := levelCofan_isColimit (fun b => boundaryTarget (lvl b) (dim b)) 3

/-- The literal source cofan injections, unchanged, and the coproduct map on them. -/
example (b : Bool) : (Cofan.mk (∐ fun b => boundarySource (lvl b) (dim b))
    (Sigma.ι fun b => boundarySource (lvl b) (dim b))).inj b =
      Sigma.ι (fun b => boundarySource (lvl b) (dim b)) b := rfl

example (b : Bool) : Sigma.ι (fun b => boundarySource (lvl b) (dim b)) b ≫ φ =
    gen (lvl b) (dim b) ≫ Sigma.ι (fun b => boundaryTarget (lvl b) (dim b)) b := by
  simp

/-- The chosen attachment along `g` at level `3`: a pushout with both legs. -/
example {B : SymmetricSpectrum} (g : (∐ fun b => boundarySource (lvl b) (dim b)) ⟶ B) :=
  level_isPushout (IsPushout.of_hasPushout g φ) 3

/-- Both original legs and their square. -/
example {B : SymmetricSpectrum} (g : (∐ fun b => boundarySource (lvl b) (dim b)) ⟶ B) :
    g ≫ pushout.inl g φ = φ ≫ pushout.inr g φ := pushout.condition

#print axioms levelEvaluation_preservesColimits
#print axioms levelCofan_isColimit
#print axioms level_isPushout
