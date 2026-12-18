/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.KhinchinStrongUniformDistribution

/-!
# Checks for strong uniform distribution
-/

open MeasureTheory
open MathlibExt.Analysis.KhinchinStrongUniformDistributionErdosProblem994Wanted

-- Recover a single exceptional set: the set is chosen before the parameter.
example : ∃ E : Set ℝ, NullMeasurableSet E volume ∧ E ⊆ Set.Ioo 0 1 ∧
    ¬ (∀ᵐ (α : ℝ) ∂volume, Filter.Tendsto
      (fun n : ℕ => ({k : ℕ | 1 ≤ k ∧ k ≤ n ∧ Int.fract ((k : ℝ) * α) ∈ E}.ncard : ℝ) / n)
      Filter.atTop (nhds (volume E).toReal)) := by
  by_contra h
  apply khinchinStrongUniformDistribution_refuted
  intro E hm hsub
  by_contra hf
  exact h ⟨E, hm, hsub, hf⟩
