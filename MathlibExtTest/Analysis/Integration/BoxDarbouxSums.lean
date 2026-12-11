/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Integration.BoxDarbouxSums

open BoxIntegral MeasureTheory Set

variable {ι : Type*} [Fintype ι] (I : Box ι)

-- A partial partition need not cover the box: the empty family's two sums are zero.
example (f : (ι → ℝ) → ℝ) : (⊥ : Prepartition I).lowerDarbouxSum f = 0 ∧
    (⊥ : Prepartition I).upperDarbouxSum f = 0 := by
  simp [Prepartition.lowerDarbouxSum, Prepartition.upperDarbouxSum]

-- Constants of either sign have equal lower and upper integrals on every box.
example (r : ℝ) : I.lowerDarbouxIntegral (fun _ => r) = r * volume.real (I : Set (ι → ℝ)) ∧
    I.upperDarbouxIntegral (fun _ => r) = r * volume.real (I : Set (ι → ℝ)) := by
  obtain ⟨hl, hlu, hu⟩ := I.darbouxIntegral_bounds (f := fun _ => r) (m := r) (M := r)
    fun _ _ => ⟨le_rfl, le_rfl⟩
  exact ⟨le_antisymm (hlu.trans hu) hl, le_antisymm hu (hl.trans hlu)⟩
