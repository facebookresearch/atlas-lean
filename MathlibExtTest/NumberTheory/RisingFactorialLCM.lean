/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Tests for LCMs of rising factorial blocks
-/
module

public import MathlibExt.NumberTheory.RisingFactorialLCM

@[expose] public section

open Nat.RisingFactorialLCM

/-- `lcm(1·2·3, 2·3·4) = 24 = 2! · lcm(3, 4)`. -/
example : risingLCM 3 2 = 24 := by decide

example : risingLCM 3 2 = Nat.factorial 2 * tailLCM 3 2 := by decide

/-- The stable shifted formula at `a = 3, r = 3, N = 2`: `lcm(3·4·5, 4·5·6) = 2! · lcm(3, …, 6)`. -/
example : shiftedRisingLCM 3 3 2 = Nat.factorial 2 * intervalLCM 3 6 := by decide

/-- Below stability (`N = 1 < r - 1 = 2`) the shifted formula can fail:
`(3)_3 = 60` but `2! · lcm(3, 4, 5) = 120`. -/
example : shiftedRisingLCM 3 3 1 = 60 ∧ 2 * intervalLCM 3 5 = 120 := by decide

/-- Zero blocks give the empty lcm `1`, also at start `0`. -/
example : shiftedRisingLCM 0 1 0 = 1 ∧ tailLCM 0 0 = 1 ∧ risingLCM 3 0 = 1 := by decide

example : 3 * columnChooseLCM 3 6 = intervalLCM 3 6 := by decide

example (r N : ℕ) (hr : 0 < r) (hN : 0 < N) :
    risingLCM r N = (r - 1).factorial * tailLCM r N :=
  risingLCM_eq_factorial_mul_tailLCM r N hr hN

end
