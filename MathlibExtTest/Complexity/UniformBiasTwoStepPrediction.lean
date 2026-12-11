/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.UniformBiasTwoStepPrediction
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Probability Finset
open scoped BigOperators

open MeasureTheory

example : (∫ p in (0:ℝ)..1,p^2*(1-p)^0)/(∫ p in (0:ℝ)..1,p^0*(1-p)^0) = 1/3 := by
  have h := (uniform_bias_two_step_prediction 0 0).2.2.1
  norm_num at h ⊢
