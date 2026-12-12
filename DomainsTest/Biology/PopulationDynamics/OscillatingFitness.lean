/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PopulationDynamics.InvasionRateSubcommunities

@[expose] public section

open Filter Topology Biology.PopulationDynamics.OscillatingFitness

-- The same auxiliary orbit obstructs the limiting-rate event arbitrarily close to the empty face.
example : ∃ (G F : ℝ → ℝ) (y : ℕ → ℝ), Continuous G ∧ Continuous F ∧
    (∀ n, y (n + 1) = G (y n)) ∧ ∀ ε : ℝ, 0 < ε → ∃ X : ℕ → ℝ,
      X 0 ∈ Set.Ioo 0 ε ∧ (∀ n, 0 < X n) ∧ (∀ n, X (n + 1) = X n * F (y n)) ∧
      ¬ ∃ l : ℝ, Tendsto (fun n : ℕ => Real.log (X n) / n) atTop (𝓝 l) := by
  obtain ⟨G, F, y, hG, hF, -, -, -, -, hy, h⟩ := exists_contracting_fitness_without_logRate
  refine ⟨G, F, y, hG, hF, hy, fun ε hε => ?_⟩
  obtain ⟨X, h₀, hp, hs, hn⟩ := h (ε / 2) (by positivity)
  refine ⟨X, ?_, hp, hs, hn⟩
  rw [h₀]
  exact ⟨by positivity, half_lt_self hε⟩
