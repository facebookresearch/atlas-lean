/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Distributions.GaussianPartialAtom
import Mathlib.Tactic.NormNum

/-! # An equal mixture of an absorbing state and a positive-variance Gaussian -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

example : ¬ IsGaussian ((2 : ℝ≥0∞)⁻¹ • Measure.dirac (0 : ℝ) +
    (2 : ℝ≥0∞)⁻¹ • gaussianReal 0 (1 / 4)) := by
  letI := nullSingletonClass_gaussianReal (μ := 0) (v := 1 / 4) (by norm_num)
  apply not_isGaussian_of_partial_atom (x := 0) <;>
    norm_num [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
