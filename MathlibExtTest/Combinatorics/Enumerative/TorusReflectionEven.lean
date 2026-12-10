/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.TorusReflectionEven

open MetaMathlibExt

private def swapDesigns : Equiv.Perm Bool := Equiv.swap false true

private theorem swapDesigns_sq : swapDesigns ^ 2 = 1 := by
  rw [swapDesigns, sq, Equiv.swap_mul_self]

-- At width two, the odd shift fixes both columns, and the even shift exchanges them.
-- On the square, a vertical shift of order two makes all cycles even in either case.
example : ∀ a b : ZMod 2,
    Fintype.card {F : ZMod 2 × ZMod 2 → Bool //
      ∀ c, F (-1 - c.1 - a, c.2 + b) = swapDesigns (F c)} =
        (if a = 1 ∧ b = 0 then 0 else 4) := by
  decide

example : torusShiftSum 2 2 (cellF 2 2) swapDesigns = 12 := by
  rw [torusShiftSum_cellF_eq_sum_card]
  decide

-- At width four and height one with the identity design action, the two kinds of shift have
-- two and three cell cycles, so both the fixed and paired columns contribute in the odd case.
example : torusShiftSum 4 1 (cellF 4 1) (1 : Equiv.Perm Bool) = 24 := by
  rw [torusShiftSum_cellF_eq_sum_card]
  decide

example : 2 * torusShiftSum 4 1 (cellF 4 1) swapDesigns =
    4 * ∑ c ∈ Nat.divisors 1, Nat.totient c *
      (Fintype.card Bool ^ (4 * 1 / Nat.lcm 2 c) +
        Fintype.card Bool ^ ((4 - 2) * 1 / Nat.lcm 2 c) *
          tileFixedCount swapDesigns c ^ (2 * 1 / c)) :=
  rectangularTorus_f_even 4 1 swapDesigns swapDesigns_sq (by decide)

example : 2 * torusShiftSum 2 2 (cellF 2 2) swapDesigns =
    2 * ∑ d ∈ Nat.divisors 2, Nat.totient d *
      (Fintype.card Bool ^ (2 ^ 2 / Nat.lcm 2 d) +
        Fintype.card Bool ^ ((2 ^ 2 - 2 * 2) / Nat.lcm 2 d) *
          tileFixedCount swapDesigns d ^ (2 * 2 / d)) :=
  squareTorus_f_even 2 swapDesigns swapDesigns_sq (by decide)
