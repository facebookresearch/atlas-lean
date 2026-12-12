/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Distributions.BetaBinomialSymmetricVariance
import Mathlib.Tactic.NormNum

/-!
# Tests for the symmetric beta-binomial variance and its moment matching
-/

namespace ProbabilityTheory

open Finset

/-- Two trials with both shapes equal to one: the variance is `2 * 4 / (4 * 3) = 2 / 3`. -/
example :
    ∑ k ∈ range 3, (k : ℝ) ^ 2 * betaBinomialPMF 2 1 1 k -
        (∑ k ∈ range 3, (k : ℝ) * betaBinomialPMF 2 1 1 k) ^ 2 = 2 / 3 := by
  rw [variance_betaBinomial_self (by norm_num)]
  norm_num

/-- Moment matching recovers the shape parameter it came from: with `C = 2` and `a = 1` the
variance is `Σ = 2`, and the inversion returns `1`. -/
example : (1 : ℝ) = ((2 * 2) ^ 2 - 4 * 2) / (8 * 2 - 4 * 2) :=
  shape_eq_of_variance_betaBinomial_self (by norm_num) (by norm_num)

end ProbabilityTheory
