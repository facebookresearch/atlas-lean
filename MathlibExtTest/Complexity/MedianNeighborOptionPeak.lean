/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.MedianNeighborOptionPeak
import Mathlib.Tactic

open Finset

-- On seven grid positions fix the median at slot three. Each of the two
-- observations flanking it is drawn independently and uniformly on its side.
-- For each possible fresh point compute the new middle of the three positions.
private def mid3 (a b c : ℕ) := max (min a b) (min (max a b) c)
private def lowerGain (a : ℕ) := ∑ u∈range 7,(3 - mid3 a 3 u)
private def upperGain (b : ℕ) := ∑ u∈range 7,(mid3 3 b u - 3)

example : (∑ a∈range 3,∑ b∈range 3,max (lowerGain a) (upperGain (4+b))) >
    max (∑ a∈range 3,∑ _b∈range 3,lowerGain a) (∑ _a∈range 3,∑ b∈range 3,upperGain (4+b)) := by
  decide
