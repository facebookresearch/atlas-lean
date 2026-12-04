/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Distributions.ZeroTruncatedPoisson
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum

/-!
# Tests for zero-truncated Poisson counts of at least two

The probability at mean `1`, `1 - 1 / (e - 1) ≈ 0.418`, and its increase from mean `1 / 2` to
mean `1`.
-/

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal

-- At mean `1`, `Pr(N ≥ 2 | N ≥ 1) = 1 - 1 / (e - 1) ≈ 0.418`.
example : 0.418 < Po(1)[|Ici 1].real (Ici 2) ∧ Po(1)[|Ici 1].real (Ici 2) < 0.419 := by
  rw [poissonMeasure_cond_real_Ici_two one_pos, NNReal.coe_one]
  have h1 := exp_one_gt_d9
  have h2 := exp_one_lt_d9
  have h3 : (0 : ℝ) < exp 1 - 1 := by linarith
  constructor
  · rw [lt_sub_comm, div_lt_iff₀ h3]
    nlinarith
  · rw [sub_lt_comm, lt_div_iff₀ h3]
    nlinarith

-- A count of mean `1` is more often at least two than a count of mean `1 / 2`.
example : Po(1 / 2)[|Ici 1].real (Ici 2) < Po(1)[|Ici 1].real (Ici 2) :=
  strictMonoOn_poissonMeasure_cond_real_Ici_two (show (0 : ℝ≥0) < 1 / 2 by norm_num)
    (show (0 : ℝ≥0) < 1 by norm_num) (by norm_num)
