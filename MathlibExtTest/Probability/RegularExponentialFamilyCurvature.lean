/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.RegularExponentialFamilyCurvature

/-!
# Tests for the curvature and noise of a regular exponential family

For the Poisson family, with log-partition function `A(θ) = e^θ` and domain `ℝ`: on `[0, 1]` the
Bregman divergence of `A` is at least a positive multiple of the squared distance, the centred count
`y - A'(θ)` has mean zero, and it is sub-exponential with parameters that do not depend on
`θ ∈ [0, 1]`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory MathlibExt.Probability
open scoped NNReal

namespace MathlibExtTest.Probability.RegularExponentialFamilyCurvature

/-- The Bregman divergence of `A(θ) = e^θ` on `[0, 1]` is at least `κ / 2` times the squared
distance, for some `κ > 0`. -/
example : ∃ κ : ℝ, 0 < κ ∧ ∀ θ₁ ∈ Set.Icc (0 : ℝ) 1, ∀ θ₂ ∈ Set.Icc (0 : ℝ) 1,
    κ / 2 * (θ₁ - θ₂) ^ 2 ≤ poissonFamily.logPartition θ₁ - poissonFamily.logPartition θ₂ -
      deriv poissonFamily.logPartition θ₂ * (θ₁ - θ₂) :=
  poissonFamily.exists_bregman_lower_bound fun _ _ => Set.mem_univ _

/-- The centred Poisson count has mean zero. -/
example (θ : ℝ) : ∫ y, (y - deriv poissonFamily.logPartition θ) ∂(poissonFamily.law θ) = 0 :=
  poissonFamily.integral_sub_deriv_law (Set.mem_univ θ)

/-- The centred Poisson count is sub-exponential, with parameters uniform in `θ ∈ [0, 1]`. -/
example : ∃ ν α : ℝ≥0, ∀ θ ∈ Set.Icc (0 : ℝ) 1,
    HasSubexponentialMGF (fun y => y - deriv poissonFamily.logPartition θ) ν α
      (poissonFamily.law θ) :=
  poissonFamily.exists_hasSubexponentialMGF_sub_deriv one_pos fun _ _ => Set.mem_univ _

end MathlibExtTest.Probability.RegularExponentialFamilyCurvature
