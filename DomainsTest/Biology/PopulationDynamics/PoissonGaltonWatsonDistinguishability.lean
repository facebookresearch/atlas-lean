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
-- Equal immigration with distinct offspring is not an equal-ratio case.
example (x : ℕ) :
    let E := fun n => {w | pathMass 1 1 n x w < pathMass 1 2 n x w}
    Tendsto (fun n => eventProb 1 2 x (E n)) atTop (𝓝 1) ∧
      Tendsto (fun n => eventProb 1 1 x (E n)) atTop (𝓝 0) :=
  separating_events (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) x

-- At initial count one these distinct affine rates cross: the first observations have identical
-- laws. Nevertheless the Hellinger integrals vanish with the horizon.
example (t : Set.Ioo (0 : ℝ) 1) : hellinger 1 2 2 1 t 1 1 = 1 ∧
    Tendsto (fun n => hellinger 1 2 2 1 t n 1) atTop (𝓝 0) := by
  refine ⟨?_, tendsto_hellinger_zero_positiveImmigration (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) t 1⟩
  have eq (w : Fin 1 → ℕ) : pathMass 1 2 1 1 w = pathMass 2 1 1 1 w := by
    simp [pathMass, add_comm (1 : ℝ≥0) 2]
  calc _ = ∑' w, pathMass 2 1 1 1 w := by
             apply tsum_congr
             intro w
             rw [eq, ← Real.rpow_add_of_nonneg (mass_nonneg ..) t.2.1.le (sub_nonneg.mpr t.2.2.le),
               show (t : ℝ) + (1 - (t : ℝ)) = 1 by ring, Real.rpow_one]
       _ = 1 := (hasSum_pathMass 2 1 1 1).tsum_eq

end
