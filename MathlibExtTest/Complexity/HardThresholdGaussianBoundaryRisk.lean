/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.HardThresholdGaussianBoundaryRisk
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Probability Finset
open scoped BigOperators

open MeasureTheory ProbabilityTheory

example (μ a : ℝ) (v : NNReal) (hv : v ≠ 0) (ha : 0 < a) :
    let h := fun x : ℝ => if x ∈ Set.Ioc (-a) a then 0 else x
    (∫ x : ℝ, ((h x-x)^2+2*(v:ℝ)*(if x ∈ Set.Ioc (-a) a then 0 else 1)-v) ∂gaussianReal μ v) <
      ∫ x : ℝ, (h x-μ)^2 ∂gaussianReal μ v := by
  exact sub_pos.mp ((hard_threshold_gaussian_boundary_risk μ a v hv ha.le).2.mpr ha)
