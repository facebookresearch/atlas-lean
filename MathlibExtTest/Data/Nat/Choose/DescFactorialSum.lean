/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Data.Nat.Choose.DescFactorialSum

/-!
# Tests for the falling-factorial moments of a row of Pascal's triangle

The order `r = 0` recovers the row sum `2 ^ n` and the order `r = 1` Mathlib's
`Nat.sum_range_mul_choose`; the row `n = 4` is checked at every order, including `r > n`, where
both sides vanish.
-/

@[expose] public section

open Finset

namespace MathlibExtTest.Data.Nat.Choose.DescFactorialSum

/-- `r = 0`: the row sum `∑_k C(n, k) = 2 ^ n`. -/
example (n : ℕ) : ∑ k ∈ range (n + 1), n.choose k = 2 ^ n := by
  simpa using Nat.sum_range_choose_mul_descFactorial n 0

/-- `r = 1`: the identity agrees with Mathlib's `Nat.sum_range_mul_choose`. -/
example (n : ℕ) :
    ∑ k ∈ range (n + 1), n.choose k * k.descFactorial 1 =
      ∑ k ∈ range (n + 1), k * n.choose k := by
  rw [Nat.sum_range_choose_mul_descFactorial, Nat.sum_range_mul_choose, Nat.descFactorial_one]

/-- The row `n = 4` at orders `0, …, 5`: `16, 32, 48, 48, 24, 0`. -/
example : (List.range 6).map (fun r => ∑ k ∈ range 5, (4 : ℕ).choose k * k.descFactorial r) =
    [16, 32, 48, 48, 24, 0] := by
  decide

/-- The closed form at the row `n = 4`, at the same orders. -/
example : (List.range 6).map (fun r => (4 : ℕ).descFactorial r * 2 ^ (4 - r)) =
    [16, 32, 48, 48, 24, 0] := by
  decide

/-- Above the row length both sides vanish. -/
example (n : ℕ) : ∑ k ∈ range (n + 1), n.choose k * k.descFactorial (n + 1) = 0 := by
  rw [Nat.sum_range_choose_mul_descFactorial, Nat.descFactorial_of_lt (Nat.lt_succ_self n),
    zero_mul]

end MathlibExtTest.Data.Nat.Choose.DescFactorialSum
