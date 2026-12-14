/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.StrongestChallengerLoop
import Mathlib.Tactic

-- Compute actual challengers' three win probabilities, without the reduced
-- contrast formula; compare two schedules conditional on all three wins.
private def wins (boost incumbent challenger : ℚ) := boost*challenger/(incumbent+boost*challenger)
private def path (b m n : ℚ) := wins b 1 m*wins b m n*wins b n 1
private def gap (b m n : ℚ) := (path b n m-path b m n)/(path b n m+path b m n)

example : gap 3 3 9=2/23 ∧ gap 5 3 9=5/51 ∧ gap 9 3 9=4/45 ∧
    gap 5 2 9<gap 5 3 9 ∧ gap 5 4 9<gap 5 3 9 := by norm_num [gap,path,wins]
