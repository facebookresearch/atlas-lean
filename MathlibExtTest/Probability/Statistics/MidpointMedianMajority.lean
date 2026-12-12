/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.MidpointMedianMajority

/-! # Midpoint medians of samples with a strict majority of one value -/

@[expose] public section

open Multiset

namespace MathlibExtTest.Probability.Statistics.MidpointMedianMajority

-- Three two-copy bases outvote both a low-depth and a high-depth base.
example : let depths := Multiset.replicate 3 (10 : ℝ) + {5, 85}
    depths.midpointMedian = 10 ∧ round (10 / depths.midpointMedian) = 1 := by
  simpa only [show 2 * (5 : ℝ) = 10 by norm_num] using
    twoCopyMajority_median_failure (D := 5) (j := 3) (by norm_num) ({5, 85} : Multiset ℝ) (by simp)

-- A two-copy majority in an even sample fixes both central order statistics.
example : let depths := Multiset.replicate 3 (6 : ℝ) + {1}
    depths.midpointMedian = 6 ∧ round (6 / depths.midpointMedian) = 1 := by
  simpa only [show 2 * (3 : ℝ) = 6 by norm_num] using
    twoCopyMajority_median_failure (D := 3) (j := 3) (by norm_num) ({1} : Multiset ℝ) (by simp)

end MathlibExtTest.Probability.Statistics.MidpointMedianMajority
