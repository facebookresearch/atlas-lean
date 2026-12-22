/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.BatchReplayCostInstability
import Mathlib.Tactic

-- Draw a retained batch length, then enumerate uniformly distributed bit masks.
-- Independent replays use disjoint bits. Count all-pass outcomes on full tickets,
-- and price the geometric wait by the number of equiprobable single-attempt masks.
private def hits (w : List ℕ) (r : ℕ) := ((List.range 5).map fun j =>
  let successful := ((List.range 16).filter fun mask => mask%2^j=0).length
  w[j]!*successful^r).sum
private def cost (w : List ℕ) := ((List.range 5).map fun j => w[j]!*2^j).sum

example : let base := [315,315,315,0,0]; let mid := [300,420,105,120,0]
          let far := [308,360,245,0,32]
          hits base 1=hits mid 1 ∧ hits mid 1=hits far 1 ∧ hits base 2=hits mid 2 ∧
          hits mid 2=hits far 2 ∧ cost mid=cost far ∧ cost far=cost base+315 ∧
          mid[3]!+mid[4]!>far[3]!+far[4]! := by decide
