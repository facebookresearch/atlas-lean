/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.SystemsBiology.FluorescenceCMEAggregation
import Mathlib.Tactic.NormNum

/-! # Boundary and non-lumpability tests for fluorescence bins -/

open FluorescenceCME Finset

-- Unequal widths separate the source denominator and the cumulative lower edge.
private def widths (i : ℕ) : ℝ := if i = 0 then 2 else 3

example : gridMatrix widths (0 : Matrix Unit Unit ℝ) (fun _ => 6) 3 (0, ()) (1, ()) = 2 ∧
    gridMatrix widths (0 : Matrix Unit Unit ℝ) (fun _ => 6) 3 (1, ()) (0, ()) = 3 := by
  norm_num [gridMatrix, gridRhs, edgeCurrent, widths, sum_range_succ]

-- Two fine initial point masses are indistinguishable in bins of width two, yet one has an
-- immediate production transition into the next bin and the other does not.
private def atCount (k : ℕ) (x : ℕ) (_g : Unit) : ℝ := if x = k then 1 else 0

example : binMass (fun _ => 2) (atCount 0) 0 () = binMass (fun _ => 2) (atCount 1) 0 () ∧
    edgeCurrent 1 (fun _ : Unit => 1) 0 (atCount 0) 2 () ≠
    edgeCurrent 1 (fun _ : Unit => 1) 0 (atCount 1) 2 () := by
  constructor
  · change (∑ x ∈ Ico 0 2, atCount 0 x ()) = ∑ x ∈ Ico 0 2, atCount 1 x ()
    norm_num [atCount, Nat.Ico_zero_eq_range, sum_range_succ]
  · norm_num [edgeCurrent, atCount]
