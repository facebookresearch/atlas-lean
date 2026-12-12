/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.UnshiftedThresholdComparison
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

open Real
example (F G : ℝ → ℝ) (h : ∀ u h : ℝ, 0 < h → G (u-h) ≤ F u ∧ F u ≤ G (u+h))
    (m : ∀ u h : ℝ, 0 < h → G (u+h)-G u ≤ 3*h^((2:ℝ)⁻¹)) : F = G := by
  funext u
  have e := unshifted_threshold_comparison F G 2 (by decide) 3 0 (by norm_num) le_rfl
    (by simpa using h) (by simpa using m) u
  norm_num at e
  exact sub_eq_zero.mp e
