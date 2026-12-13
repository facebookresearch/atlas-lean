/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.FourAlarmDirectionBound
import Mathlib.Tactic

open Finset

-- Count the two directed observed words under all six true phases and sixteen
-- independent corruption masks; a false bit is hit on one of three tickets,
-- and a true bit on two. No reversal formula is used to obtain the counts.
private def hit (i : ℕ) := ([0,0,1,1,0,1] : List ℕ)[i%6]!
private def votes (word : ℕ) := ∑ t∈range 6,∏ j∈range 4,
  if word.testBit (3-j) then 1+hit (t+j) else 2-hit (t+j)

example : votes 13=votes 11+3 ∧ 0<votes 11 := by decide
