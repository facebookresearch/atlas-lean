/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Neuroscience.ThresholdNeuronSelectivity

open MeasureTheory Metric NormedSpace Set ThresholdNeuron
open scoped RealInnerProductSpace

-- Even at the upper threshold endpoint of the cylinder the response is strict.
example {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (hx : ‖x‖ = 1) :
    (3 / 4 : ℝ) < ⟪normalize x, x⟫_ℝ := by
  apply detects_of_mem_parameterCylinder (D := 1 / 4) hx.le (by norm_num) (by rw [hx]; norm_num)
  norm_num [parameterCylinder, hx, Metric.mem_ball]

-- At n = 2, M = 1 and D = 1/4, the expression in (17) has no maximum on its open interval.
-- Any proposed maximizer improves at its midpoint with the excluded upper endpoint.
example : let f := fun ε : ℝ => (1 - (1 - ε) ^ 2) *
      (1 - (1 - ((1 - ε - 2 * (1 / 4)) / (1 + 1 / 4)) ^ 2) / 2)
    ¬ ∃ ε ∈ Ioo (0 : ℝ) (1 / 2), ∀ δ ∈ Ioo (0 : ℝ) (1 / 2), f δ ≤ f ε := by
  dsimp only
  rintro ⟨ε, ⟨h₀, h₁⟩, hbest⟩
  let t := 1 / 2 - ε
  have ht : 0 < t := sub_pos.mpr h₁
  specialize hbest (ε + t / 2) ⟨by linarith, by dsimp [t]; linarith⟩
  have hpos : 0 < t / 4 + 39 / 200 * t ^ 2 + 7 / 25 * t ^ 3 + 3 / 10 * t ^ 4 := by positivity
  dsimp [t] at hpos hbest
  linarith only [hpos, hbest]
