/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.MajorityLevelDimensionRatio
import Mathlib.Tactic

open BooleanCube Finset
open scoped BigOperators

-- The third level drops by a factor of five eighths from three to five voters.
example : let B := fun t : ℕ => (t.centralBinom:ℝ)/4^t
    let W := fun t : ℕ => ((2*t+1).choose 3:ℝ)*(B t*(t.choose 1:ℝ)/((2*t).choose 2:ℝ))^2
    W 2=W 1*(5/8) := by
  intro B W
  have h := (majority_level_dimension_ratio 1 0 (by decide)).2.1
  change W 2=W 1*(1-(3:ℝ)/((3+1)*(3+2-3))) at h
  convert h using 2; norm_num
