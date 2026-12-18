/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.EarthScience.HasselmannStochasticClimate

/-!
# Hasselmann stochastic climate model checks

Elaboration checks of `EarthScience.hasselmann_stochasticClimateModel` with `C = 1`, `λ = 2`
and `σ = 3`: the start, and the rate `λ / C = 2` and amplitude `σ / C = 3` of the stationary
Ornstein–Uhlenbeck process.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace PhyslibExtTest.EarthScience.HasselmannStochasticClimate

-- The model starts at its initial anomaly.
example {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (X₀ : Ω → ℝ) (ω : Ω) :
    ouPathSolution (2 / 1) (3 / 1) (X₀ ω) (fun u ↦ B (Real.toNNReal u) ω) ((0 : ℝ≥0) : ℝ) =
      X₀ ω :=
  (EarthScience.hasselmann_stochasticClimateModel hB one_pos two_pos 3 X₀).1 ω

-- With `X₀ ~ N(0, 9/4)` independent of `B`, the model is stationary with rate `2`, amplitude `3`.
example {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (X₀ : Ω → ℝ)
    (hX₀ : HasLaw X₀ (gaussianReal 0 ((3 : ℝ) ^ 2 / (2 * 1 * 2)).toNNReal) P)
    (hind : IndepFun X₀ (fun ω t ↦ B t ω) P) :
    IsStationaryOrnsteinUhlenbeck (2 / 1) (3 / 1)
      (fun (t : ℝ≥0) ω ↦ ouPathSolution (2 / 1) (3 / 1) (X₀ ω)
        (fun u ↦ B (Real.toNNReal u) ω) t) P :=
  (EarthScience.hasselmann_stochasticClimateModel hB one_pos two_pos 3 X₀).2.2 hX₀ hind

end PhyslibExtTest.EarthScience.HasselmannStochasticClimate
