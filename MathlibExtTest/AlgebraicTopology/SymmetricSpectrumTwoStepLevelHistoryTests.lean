/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua, Codex
module

public import MathlibExt.AlgebraicTopology.SymmetricSpectrumLevelEvaluation

/-!
# Consumer: a two-step point-set history of free boundary attachments, evaluated at a level

Using only the level-evaluation module, two batches of literal free boundary generators
`F_n(∂Δ[m]₊ ⟶ Δ[m]₊)` are attached by chosen pushouts, `X₀ --inl₁--> X₁ --inl₂--> X₂`. At every
level the two attaching squares stay pushouts, and the connecting map `inl₁ ≫ inl₂` is carried to
the composite of the level images of the two left legs. The level wedge of the literal coproduct
cofans of each batch is the module's `levelCofan_isColimit`, which is not reproved here.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory Limits MathlibExt.SpectraSource Simplicial
open MathlibExt.SpectraSource.SymmetricSpectrum.LevelEvaluation

attribute [local instance] symmetricSpectrum_hasColimitsOfSize levelEvaluation_preservesColimits

/-- The literal free boundary generator. -/
abbrev gen (n m : ℕ) : boundarySource n m ⟶ boundaryTarget n m :=
  (PointedSSet.addBasepoint ⋙ SymmetricSpectrum.free n).map (SSet.boundary m).ι

/-- The coproduct map of a labelled batch of generators. -/
abbrev batch {ι : Type} (n m : ι → ℕ) :
    (∐ fun i => boundarySource (n i) (m i)) ⟶ ∐ fun i => boundaryTarget (n i) (m i) :=
  Limits.Sigma.map fun i => gen (n i) (m i)

section General

variable {ι₁ ι₂ : Type} (n₁ m₁ : ι₁ → ℕ) (n₂ m₂ : ι₂ → ℕ) {X₀ : SymmetricSpectrum}
  (g₁ : (∐ fun i => boundarySource (n₁ i) (m₁ i)) ⟶ X₀)
  (g₂ : (∐ fun i => boundarySource (n₂ i) (m₂ i)) ⟶ pushout g₁ (batch n₁ m₁)) (k : ℕ)

/-- Both attaching squares stay pushouts at level `k`, with both legs. -/
example : IsPushout ((SymmetricSpectrum.evaluation k).map g₁)
    ((SymmetricSpectrum.evaluation k).map (batch n₁ m₁))
    ((SymmetricSpectrum.evaluation k).map (pushout.inl g₁ (batch n₁ m₁)))
    ((SymmetricSpectrum.evaluation k).map (pushout.inr g₁ (batch n₁ m₁))) :=
  level_isPushout (IsPushout.of_hasPushout _ _) k

example : IsPushout ((SymmetricSpectrum.evaluation k).map g₂)
    ((SymmetricSpectrum.evaluation k).map (batch n₂ m₂))
    ((SymmetricSpectrum.evaluation k).map (pushout.inl g₂ (batch n₂ m₂)))
    ((SymmetricSpectrum.evaluation k).map (pushout.inr g₂ (batch n₂ m₂))) :=
  level_isPushout (IsPushout.of_hasPushout _ _) k

/-- The selected connecting map `inl₁ ≫ inl₂` at level `k` is the composite of the level images of
both left legs. -/
example : (SymmetricSpectrum.evaluation k).map
      (pushout.inl g₁ (batch n₁ m₁) ≫ pushout.inl g₂ (batch n₂ m₂)) =
    (SymmetricSpectrum.evaluation k).map (pushout.inl g₁ (batch n₁ m₁)) ≫
      (SymmetricSpectrum.evaluation k).map (pushout.inl g₂ (batch n₂ m₂)) :=
  Functor.map_comp _ _ _

/-- The level wedge of each batch's literal source cofan, from the module. -/
example := levelCofan_isColimit (fun i => boundarySource (n₁ i) (m₁ i)) k
example := levelCofan_isColimit (fun i => boundarySource (n₂ i) (m₂ i)) k

/-- Each batch-`1` cell, followed by the connecting map, equals the generator, its target
injection, `inr₁` and `inl₂`, at level `k`. -/
example (a : ι₁) : (SymmetricSpectrum.evaluation k).map
      (Sigma.ι (fun i => boundarySource (n₁ i) (m₁ i)) a ≫ g₁ ≫
        pushout.inl g₁ (batch n₁ m₁) ≫ pushout.inl g₂ (batch n₂ m₂)) =
    (SymmetricSpectrum.evaluation k).map
      (gen (n₁ a) (m₁ a) ≫ Sigma.ι (fun i => boundaryTarget (n₁ i) (m₁ i)) a ≫
        pushout.inr g₁ (batch n₁ m₁) ≫ pushout.inl g₂ (batch n₂ m₂)) := by
  congr 1
  rw [pushout.condition_assoc]
  simp

end General

section Fixture

/-- Batch `1`: `true ↦ (1, 2)`, `false ↦ (2, 1)`. Batch `2`: `true ↦ (1, 1)`, `false ↦ (3, 2)`. -/
def lvl₁ : Bool → ℕ := fun b => if b then 1 else 2
def dim₁ : Bool → ℕ := fun b => if b then 2 else 1
def lvl₂ : Bool → ℕ := fun b => if b then 1 else 3
def dim₂ : Bool → ℕ := fun b => if b then 1 else 2

example : lvl₁ true = 1 ∧ dim₁ true = 2 ∧ lvl₁ false = 2 ∧ dim₁ false = 1 ∧
    lvl₂ true = 1 ∧ dim₂ true = 1 ∧ lvl₂ false = 3 ∧ dim₂ false = 2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

variable {X₀ : SymmetricSpectrum} (g₁ : (∐ fun b => boundarySource (lvl₁ b) (dim₁ b)) ⟶ X₀)
  (g₂ : (∐ fun b => boundarySource (lvl₂ b) (dim₂ b)) ⟶ pushout g₁ (batch lvl₁ dim₁))

/-- The fixture at level `3` (statements inferred from the module theorems). -/
example := level_isPushout (IsPushout.of_hasPushout g₁ (batch lvl₁ dim₁)) 3
example := level_isPushout (IsPushout.of_hasPushout g₂ (batch lvl₂ dim₂)) 3
example := (SymmetricSpectrum.evaluation 3).map_comp
  (pushout.inl g₁ (batch lvl₁ dim₁)) (pushout.inl g₂ (batch lvl₂ dim₂))
example := levelCofan_isColimit (fun b => boundarySource (lvl₂ b) (dim₂ b)) 3

end Fixture
