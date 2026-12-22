/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SlidingMajorityChangeStreak
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- Bridge the change-bit formula to actual majority *values* on four sites.
-- Disjoint triples of fair change bits give the same pair probability as the
-- two overlapping cases, since the two sums factor over the separate blocks.
example (a b c d : Bool) :
    let M := fun x y z : Bool => (x && y)||(x && z)||(y && z)
    (M a b c ^^ M b c d)=((b ^^ c) && ((a ^^ b)==(c ^^ d))) := by
  decide +revert

example :
    let F := fun a b c : Bool => b && (a==c)
    (∑ a : Bool,∑ b : Bool,∑ c : Bool,∑ x : Bool,∑ y : Bool,∑ z : Bool,
      if F a b c && F x y z then (1/64:ℚ) else 0)=1/16 := by
  norm_num [Fintype.sum_bool]
