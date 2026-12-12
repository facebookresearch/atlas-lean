/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LehmannHalfPowerSignPatternCounts

example : Nat.card {x : ZMod 85 // x ^ 42 = -1} = 4 := by
  have h := (MetaMathlibExt.lehmann_half_power_sign_pattern_counts 85 3 (by decide)
    (by decide)).2.1
  exact h.trans (by decide +kernel)

example : Nat.card {x : ZMod 561 // x ^ 280 = -1} = 0 := by
  have h := (MetaMathlibExt.lehmann_half_power_sign_pattern_counts 561 3 (by decide)
    (by decide)).2.1
  exact h.trans (by decide +kernel)
