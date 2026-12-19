/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ShortestGaussianInterval
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Probability Finset
open scoped BigOperators

open MeasureTheory ProbabilityTheory

example (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) (c : ℝ) (hc : c ≠ 0) :
    let q := cdfQuantile (gaussianReal 0 1) ((1+p)/2)
    cdf (gaussianReal 0 1) (c+q)-cdf (gaussianReal 0 1) (c-q) < p := by
  exact lt_of_not_ge (fun h => hc ((shortest_gaussian_interval p hp).2.2.2.2 c |>.mp h))
