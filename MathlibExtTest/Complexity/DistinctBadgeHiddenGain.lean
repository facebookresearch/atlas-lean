/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.DistinctBadgeHiddenGain
import Mathlib.Tactic

-- Extend actual lists of badges by each possible final name and pick
-- uniformly from the deduplicated list. Six tickets implement any of
-- the three possible distinct-name counts.
private def share (seen : List ℕ) := if 0∈seen then 6/seen.eraseDups.length else 0
private def tally (a b : ℕ) : ℕ → List ℕ → ℕ
  | 0, w => 2*share (0::w)-share (1::w)-share (2::w)
  | n+1, w => a*tally a b n (0::w)+b*tally a b n (1::w)+b*tally a b n (2::w)

-- At two background draws the optimizer is 4/9; compare with equal
-- per-name traffic and with a half-and-half team assignment.
example : tally 1 1 2 []=30 ∧ tally 2 1 2 []=52 ∧ tally 8 5 2 []=1044 ∧
    tally 8 5 4 []=114756 := by decide
