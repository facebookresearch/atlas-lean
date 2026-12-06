/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua, Codex
module

public import MathlibExt.AlgebraicTopology.SymmetricSpectrumFreeBoundaryCellComplex

/-!
# Level readbacks of free boundary cofans, attachments and two-step histories

For a labelled family of free boundary generators, the level injections of the literal source and
target cofans commute with the level image of the coproduct map (`level_sigma_ι_map`), and level `k`
of the chosen pushout of the coproduct map along an attaching map is a pushout with both legs
(`level_attachment_isPushout`). For the two-step history of
`SymmetricSpectrumFreeBoundaryCellComplex`, the level image of the connecting map is the composite
of the level images of the two left legs (`level_connecting`), and the final cell legs of both
batches satisfy their attaching equations after evaluation (`level_cellLeg₂_eq`,
`level_cellLeg₁_eq`).

The level colimit facts used are those of `SymmetricSpectrumLevelEvaluation`. No model structure is
asserted.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.SpectraSource.SymmetricSpectrum.LevelEvaluation

open _root_.CategoryTheory _root_.CategoryTheory.Limits MathlibExt.SpectraSource Simplicial

attribute [local instance] symmetricSpectrum_hasColimitsOfSize

/-- The level injections of a labelled family of free boundary generators are compatible with the
coproduct map. -/
theorem level_sigma_ι_map {ι : Type} (n m : ι → ℕ) (i : ι) (k : ℕ) :
    (SymmetricSpectrum.evaluation k).map (Sigma.ι (fun i => boundarySource (n i) (m i)) i) ≫
        (SymmetricSpectrum.evaluation k).map
          (_root_.CategoryTheory.Limits.Sigma.map fun i => freeBoundaryGenerator (n i) (m i)) =
      (SymmetricSpectrum.evaluation k).map (freeBoundaryGenerator (n i) (m i)) ≫
        (SymmetricSpectrum.evaluation k).map
          (Sigma.ι (fun i => boundaryTarget (n i) (m i)) i) := by
  rw [← Functor.map_comp, ← Functor.map_comp, sigma_ι_map]

/-- **The chosen successor attachment at level `k`.** For a labelled family of free boundary
generators and an attaching map `g`, level `k` of the chosen pushout of the coproduct map along `g`
is a pushout with both legs. -/
theorem level_attachment_isPushout {ι : Type} (n m : ι → ℕ) {B : SymmetricSpectrum}
    (g : (∐ fun i => boundarySource (n i) (m i)) ⟶ B) (k : ℕ) :
    IsPushout ((SymmetricSpectrum.evaluation k).map g)
      ((SymmetricSpectrum.evaluation k).map
        (_root_.CategoryTheory.Limits.Sigma.map fun i => freeBoundaryGenerator (n i) (m i)))
      ((SymmetricSpectrum.evaluation k).map (pushout.inl g
        (_root_.CategoryTheory.Limits.Sigma.map fun i => freeBoundaryGenerator (n i) (m i))))
      ((SymmetricSpectrum.evaluation k).map (pushout.inr g
        (_root_.CategoryTheory.Limits.Sigma.map fun i => freeBoundaryGenerator (n i) (m i)))) :=
  level_isPushout (IsPushout.of_hasPushout _ _) k

variable {ι₁ ι₂ : Type} (n₁ m₁ : ι₁ → ℕ) (n₂ m₂ : ι₂ → ℕ)

variable {X₀ : SymmetricSpectrum} (g₁ : (∐ fun i => boundarySource (n₁ i) (m₁ i)) ⟶ X₀)
variable (g₂ : (∐ fun i => boundarySource (n₂ i) (m₂ i)) ⟶ stage₁ n₁ m₁ g₁)

/-- The level image of the connecting map is the composite of the level images of the two left
legs. -/
theorem level_connecting (k : ℕ) :
    (SymmetricSpectrum.evaluation k).map (connecting n₁ m₁ n₂ m₂ g₁ g₂) =
      (SymmetricSpectrum.evaluation k).map (pushout.inl g₁ (batchMap n₁ m₁)) ≫
        (SymmetricSpectrum.evaluation k).map (pushout.inl g₂ (batchMap n₂ m₂)) :=
  Functor.map_comp _ _ _

/-- The final batch-`2` cell leg after level evaluation. -/
theorem level_cellLeg₂_eq (b : ι₂) (k : ℕ) :
    (SymmetricSpectrum.evaluation k).map
        (Sigma.ι (fun i => boundarySource (n₂ i) (m₂ i)) b ≫ g₂ ≫
          pushout.inl g₂ (batchMap n₂ m₂)) =
      (SymmetricSpectrum.evaluation k).map (freeBoundaryGenerator (n₂ b) (m₂ b)) ≫
        (SymmetricSpectrum.evaluation k).map
          (Sigma.ι (fun i => boundaryTarget (n₂ i) (m₂ i)) b ≫
            pushout.inr g₂ (batchMap n₂ m₂)) := by
  rw [← Functor.map_comp, cellLeg₂_eq]

/-- The final batch-`1` cell leg after level evaluation. -/
theorem level_cellLeg₁_eq (a : ι₁) (k : ℕ) :
    (SymmetricSpectrum.evaluation k).map
        (Sigma.ι (fun i => boundarySource (n₁ i) (m₁ i)) a ≫ g₁ ≫
          connecting n₁ m₁ n₂ m₂ g₁ g₂) =
      (SymmetricSpectrum.evaluation k).map (freeBoundaryGenerator (n₁ a) (m₁ a)) ≫
        (SymmetricSpectrum.evaluation k).map
          (Sigma.ι (fun i => boundaryTarget (n₁ i) (m₁ i)) a ≫
            pushout.inr g₁ (batchMap n₁ m₁) ≫ pushout.inl g₂ (batchMap n₂ m₂)) := by
  rw [← Functor.map_comp, cellLeg₁_eq]

end MathlibExt.SpectraSource.SymmetricSpectrum.LevelEvaluation
