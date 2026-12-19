/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.GaussianScoreMatchingRiskGap
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Probability Finset
open scoped BigOperators

open Real ProbabilityTheory

example {I : Type*} [Fintype I] [Nonempty I] (x : I → ℝ) (center : (𝔼 i, x i) = 0)
    (unit : (𝔼 i, x i^2) = 1) :
    let L := fun y => log (gaussianPDFReal 0 1 y)
    (𝔼 i, ((deriv L (x i))^2 + 2*deriv (deriv L) (x i))) = -1 := by
  intro L
  have h := (gaussian_score_matching_risk_gap x (by simp [center,unit])).1 0 1 one_ne_zero
  simpa [L,center,unit] using h
