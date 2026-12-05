/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.WeightedDavenportNondivisibleProduct

/-! # The remainder threshold in products of cyclic groups -/

namespace MetaMathlibExt

-- For n = 6 and m = 2 the divisor is 5 and the remainder is 1.
-- Both weights are positive; the weight 3 is not a unit modulo 6.
example : weightedDavenport {1, 3} (ZMod 6 × ZMod 6) = 3 := by
  have h := weightedDavenport_zmod_prod_of_not_dvd 2 6 1 (by decide) (by decide)
    (by decide) {1, 3} (by decide) (by decide) (by decide) (by decide) (by decide)
  exact h.trans (by decide +kernel)

-- For n = 18 and m = 3 the ceiling divisor is 8, with remainder 2.
example : weightedDavenport {6} (ZMod 18 × ZMod 18) = 5 := by
  have h := weightedDavenport_zmod_prod_of_not_dvd 3 18 1 (by decide) (by decide)
    (by decide) {6} (by decide) (by decide) (by decide) (by decide) (by decide)
  exact h.trans (by decide +kernel)

-- Increasing the multiplier to 2 breaks the strict inequality in the same example.
example : ¬ ((2 - 1) * 8 < 2 * (18 % 8) : Prop) := by decide

end MetaMathlibExt
