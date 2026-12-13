/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.RollingMajorityEvenContinuation
import Mathlib.Tactic

open Finset

-- Count words, not binomial middle pieces. The two extra slots for the three-vote
-- window are already present in the stream used for the one-vote window.
private def verdict (s k t : ℕ) := decide (k<(∑ j∈range (2*k+1),if s.testBit (t+j) then 1 else 0))
private def streak (s k n : ℕ) := (List.range n).all fun t => verdict s k t != verdict s k (t+1)
private def words (k n : ℕ) := ∑ i∈range 8,∑ j∈range 16,if streak (16*i+j) k n then 1 else 0

example : words 0 1=2*words 0 2 ∧ words 1 1=4*words 1 2 ∧
    words 1 3=2*words 1 4 ∧ 0<words 1 4 := by decide
