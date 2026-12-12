/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.GaussianShiftWindowCost
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

open ProbabilityTheory MeasureTheory

example (G : ℝ → ℝ) (h e : ℝ) (hh : 0 ≤ h)
    (sand : ∀ x, cdf (gaussianReal 0 1) (x - h) - e ≤ G x ∧
      G x ≤ cdf (gaussianReal 0 1) (x + h) + e) (x : ℝ) :
    |G x - cdf (gaussianReal 0 1) x| ≤ 2 * cdf (gaussianReal 0 1) (h / 2) - 1 + e :=
  (gaussian_shift_window_cost h hh).2.1 G e sand x
