/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.StatisticalGenetics.LocalGeneticCorrelation
import Mathlib.Tactic.NormNum

/-!
# Tests for the local genetic correlation between gene expression and a trait

With a trait sample of size four and a local trait heritability of one, a TWAS statistic of two
gives a correlation estimate of one, and the estimate is zero when the trait input is zero.
-/

public section

namespace DomainsTest.Biology.StatisticalGenetics.LocalGeneticCorrelation

open WantedExt.Biology.LocalGeneticCorrelationWanted

example : correlationEstimator 4 1 2 = 1 := by
  have h : Real.sqrt ((4 : ℕ) * 1 : ℝ) = 2 := by
    rw [show ((4 : ℕ) * 1 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [correlationEstimator, h]
  norm_num

example (z : ℝ) : correlationEstimator 4 0 z = 0 := by
  simp [correlationEstimator]

end DomainsTest.Biology.StatisticalGenetics.LocalGeneticCorrelation
