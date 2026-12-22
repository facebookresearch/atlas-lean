/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CensoredTieCutoffCalibration
import Mathlib.Tactic

-- Two independent three-price offer catalogues. Enumerate all raw bid pairs;
-- suppress only the seller identity when the winning offer is zero. Compare
-- opposite tie priorities with a first-bidder grade mass that stays unchanged.
private def mass (a b : List ℕ) (first : Bool) (k tag : ℕ) := ((List.range 3).map fun i =>
  ((List.range 3).map fun j => if max i j=k ∧ (k=0 ∨ (decide (j < i) || (decide (j = i) && first))=(tag==1))
    then a[i]!*b[j]! else 0).sum).sum
-- K=1, x=1/3, y=2/3; successive CDF ratios constant; partner ratios 1/2 and 1/4.
private def row (k t : ℕ) := mass [1,2,6] [1,1,2] false k t*4==mass [4,2,3] [1,3,12] true k t

example : (List.range 3).all (fun k => row k 0 && row k 1)=true ∧ (1:ℕ)≠4 := by decide
