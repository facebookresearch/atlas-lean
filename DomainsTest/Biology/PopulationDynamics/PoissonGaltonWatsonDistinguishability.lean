/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationDynamics.PoissonGaltonWatsonDistinguishability

/-! Tests for event probabilities and the direction of contiguity at criticality. -/

@[expose] public section

open PoissonGaltonWatson Filter Topology
open scoped NNReal

example (α β : ℝ≥0) (x n : ℕ) : eventProb α β x (Set.univ : Set (Fin n → ℕ)) = 1 := by
  simpa [eventProb] using (hasSum_pathMass α β n x).tsum_eq

-- When A is critical and H supercritical, A is contiguous to H, but not conversely.
example : (∀ E : (n : ℕ) → Set (Fin n → ℕ),
      Tendsto (fun n => eventProb 0 2 1 (E n)) atTop (𝓝 0) →
      Tendsto (fun n => eventProb 0 1 1 (E n)) atTop (𝓝 0)) ∧
    ∃ E : (n : ℕ) → Set (Fin n → ℕ), Tendsto (fun n => eventProb 0 1 1 (E n)) atTop (𝓝 0) ∧
      ¬ Tendsto (fun n => eventProb 0 2 1 (E n)) atTop (𝓝 0) :=
  ⟨contiguous_noImmigration (by norm_num) (by norm_num) le_rfl 1,
    not_contiguous_noImmigration (by norm_num) (by norm_num) (by norm_num) (by decide)⟩

end
