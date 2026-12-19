/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ArcsineWeightWallisBounds
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

open Real MathlibExt.Analysis.SpecialFunctions.ArcsinTaylorSeries

/-- Both bounds at `j = 0`, with the proposition typed explicitly. -/
example : (2 / π) * sqrt (2 / π) ≤
      (2 * (0 : ℕ) + 1 : ℝ) * sqrt (2 * (0 : ℕ) + 1) *
        ((2 / π) * centralBinomialCoeff 0 / (2 * (0 : ℕ) + 1)) ∧
    (2 * (0 : ℕ) + 1 : ℝ) * sqrt (2 * (0 : ℕ) + 1) *
        ((2 / π) * centralBinomialCoeff 0 / (2 * (0 : ℕ) + 1)) ≤
      (2 / π) * sqrt (2 / π) * sqrt (1 + 1 / (2 * (0 : ℕ) + 1)) :=
  arcsine_weight_wallis_bounds.2.1 0

/-- At `j = 0` the scaled weight is `2 / π`, so `(2/π)^(3/2) ≤ 2/π ≤ (2/π)^(3/2) √2`. -/
example : (2 / π) * sqrt (2 / π) ≤ 2 / π ∧ 2 / π ≤ (2 / π) * sqrt (2 / π) * sqrt 2 := by
  have h := arcsine_weight_wallis_bounds.2.1 0
  norm_num [centralBinomialCoeff] at h ⊢
  exact h
