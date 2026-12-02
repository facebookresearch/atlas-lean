/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.ChocolateBarFloorQuotient

/-! # Regression tests for floor-quotient chocolate bars -/

namespace MetaMathlibExt

-- Cutting the first coordinate from 2 to 1 clamps the height from 1 to 0.
example : min ((1 + 1 : ℕ) / 3) 1 = 0 := by decide

example : heightChocolateBarGrundy (fun v ↦ (v 0 + v 1) / 3) ![1, 1] 0 = 0 :=
  (heightChocolateBarGrundy_add_div_eq_zero_iff (by decide) (by decide)).2 (by decide)

example : heightChocolateBarGrundy (fun v ↦ (v 0 + v 1) / 3) ![2, 1] 1 ≠ 0 :=
  fun h ↦ (by decide : (2 ^^^ 1 ^^^ 1 : ℕ) ≠ 0)
    ((heightChocolateBarGrundy_add_div_eq_zero_iff (by decide) (by decide)).1 h)

-- A nonzero XOR-zero height, for a divisor larger than three.
example : heightChocolateBarGrundy (fun v ↦ (v 0 + v 1) / 7) ![4, 5] 1 = 0 :=
  (heightChocolateBarGrundy_add_div_eq_zero_iff (by decide) (by decide)).2 (by decide)

end MetaMathlibExt
