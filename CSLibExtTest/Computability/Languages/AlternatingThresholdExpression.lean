/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Languages.AlternatingThresholdExpression

/-! # Threshold equality, initial polarity, and trailing letters -/

namespace CSLibExtTest.AlternatingThresholdExpression

open AlternatingThreshold

-- Four genuine changes in 00100110; repeating letters inside any earlier run does not count.
example : [false,false,true,false,false,true,true,false] ∈ (branch false 4).matches' ∧
    [false,false,true,false,false,true,true,false] ∉ (branch true 4).matches' := by
  simp only [← RegularExpression.rmatch_iff_matches']; decide

-- Three changes do not breach a budget of three. The next opposite bit crosses it; further
-- bits, regardless of their polarity, cannot undo the crossing.
example : [true,false,true,false] ∉ (branch false 4 + branch true 4).matches' ∧
    [true,false,true,false,true,true,false] ∈ (branch false 4 + branch true 4).matches' := by
  simp only [← RegularExpression.rmatch_iff_matches']; decide

example : [] ∉ (branch false 1 + branch true 1).matches' ∧
    [true,true,false] ∈ (branch false 1 + branch true 1).matches' := by
  simp only [(threshold 0).1]; decide

end CSLibExtTest.AlternatingThresholdExpression
