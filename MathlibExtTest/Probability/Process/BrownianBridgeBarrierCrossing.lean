/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Process.BrownianBridgeBarrierCrossing

/-! Instances of the barrier crossing probability of a Brownian bridge. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace BrownianBridgeBarrierCrossingTest

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

-- A unit-rate bridge from `0` to `0` over one time unit reaches `1` with probability `e⁻²`,
-- although neither endpoint crosses.
example (hW : IsBrownianReal W P) (hcont : ∀ ω, Continuous fun t ↦ W t ω) :
    P.real {ω | (1 : ℝ) ≤ ⨆ t : Set.Icc (0 : ℝ≥0) 1, ((0 : ℝ) + (t : ℝ) / (1 : ℝ≥0) * (0 - 0) +
      1 * W t ω - (t : ℝ) / (1 : ℝ≥0) * (1 * W 1 ω))} = Real.exp (-2) := by
  have h := ((hW.bridge_barrier_crossing hcont).1 1 one_pos 0 0 1 one_pos one_pos).1
  norm_num at h ⊢
  exact h

-- The same bridge stays below `1` with probability `1 - e⁻²`.
example (hW : IsBrownianReal W P) (hcont : ∀ ω, Continuous fun t ↦ W t ω) :
    P.real {ω | ⨆ t : Set.Icc (0 : ℝ≥0) 1, ((0 : ℝ) + (t : ℝ) / (1 : ℝ≥0) * (0 - 0) +
      1 * W t ω - (t : ℝ) / (1 : ℝ≥0) * (1 * W 1 ω)) < 1} = 1 - Real.exp (-2) := by
  have h := ((hW.bridge_barrier_crossing hcont).1 1 one_pos 0 0 1 one_pos one_pos).2.2.1
  norm_num at h ⊢
  exact h

-- With variance rate `4` the exponent is divided by `4`.
example (hW : IsBrownianReal W P) (hcont : ∀ ω, Continuous fun t ↦ W t ω) :
    P.real {ω | (1 : ℝ) ≤ ⨆ t : Set.Icc (0 : ℝ≥0) 1, ((0 : ℝ) + (t : ℝ) / (1 : ℝ≥0) * (0 - 0) +
      2 * W t ω - (t : ℝ) / (1 : ℝ≥0) * (2 * W 1 ω))} = Real.exp (-(1 / 2)) := by
  have h := (hW.bridge_barrier_crossing hcont).2.1 1 one_pos 2 two_pos 0 0 1 one_pos one_pos
  norm_num at h ⊢
  exact h

-- A lower level: the bridge from `0` to `0` over one time unit reaches `-1` with probability `e⁻²`.
example (hW : IsBrownianReal W P) (hcont : ∀ ω, Continuous fun t ↦ W t ω) :
    P.real {ω | ⨅ t : Set.Icc (0 : ℝ≥0) 1, ((0 : ℝ) + (t : ℝ) / (1 : ℝ≥0) * (0 - 0) +
      1 * W t ω - (t : ℝ) / (1 : ℝ≥0) * (1 * W 1 ω)) ≤ -1} = Real.exp (-2) := by
  have h := (hW.bridge_barrier_crossing hcont).2.2.2.2.2 1 one_pos 0 0 (-1)
    (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact h

-- A bridge that ends at the level reaches it surely.
example (hW : IsBrownianReal W P) (hcont : ∀ ω, Continuous fun t ↦ W t ω) :
    P.real {ω | (1 : ℝ) ≤ ⨆ t : Set.Icc (0 : ℝ≥0) 1, ((0 : ℝ) + (t : ℝ) / (1 : ℝ≥0) * (1 - 0) +
      1 * W t ω - (t : ℝ) / (1 : ℝ≥0) * (1 * W 1 ω))} = 1 :=
  (hW.bridge_barrier_crossing hcont).2.2.1 1 one_pos 0 1 1 (Or.inr le_rfl)

end BrownianBridgeBarrierCrossingTest
