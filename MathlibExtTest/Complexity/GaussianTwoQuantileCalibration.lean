/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.GaussianTwoQuantileCalibration
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Probability Finset
open scoped BigOperators

open Set ProbabilityTheory MeasureTheory

example (x y : ℝ) (hxy : x < y) : ∃! mv : ℝ × NNReal,mv.2≠0 ∧
    cdfQuantile (gaussianReal mv.1 mv.2) (1/4)=x ∧ cdfQuantile (gaussianReal mv.1 mv.2) (3/4)=y :=
  (gaussian_two_quantile_calibration (1/4) (3/4) ⟨by norm_num,by norm_num⟩
    ⟨by norm_num,by norm_num⟩ (by norm_num) x y hxy).2.1
