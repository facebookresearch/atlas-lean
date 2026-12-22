/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ServiceGapInspectionSafety
import Mathlib.Tactic

-- Sample an actual slot from cycles with three short gaps per long gap.
-- Count how often there are more than k slots left, including the sampled
-- one. Removing one slot from every short gap reduces the cycle time but
-- increases the probability of a residual longer than two slots.
private def rows (gaps : List ℕ) := gaps.flatMap fun g => (List.range g).map (g-·)
private def tails (gaps : List ℕ) (k : ℕ) := ((rows gaps).filter fun x => k<x).length

example :
    let old := [2,2,2,6]; let new := [1,1,1,6]
    (rows new).length<(rows old).length ∧
      tails new 2*(rows old).length>tails old 2*(rows new).length ∧
      tails new 1*(rows old).length<tails old 1*(rows new).length := by decide
