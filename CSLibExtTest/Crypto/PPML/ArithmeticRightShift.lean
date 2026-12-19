/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.PPML.ArithmeticRightShift
import Mathlib.Tactic.NormNum

/-! Signed-wrap directions, low carries, and exact counts over all first shares. -/

namespace Cslib.Crypto.PPML.ShareDivision.Tests

-- Two positive 7s make -2 as a signed four-bit word. Both corrections are needed:
-- the quotient is 1 + 1 - 4 + 1 = -1 rather than 2 or -2.
example : corr (14 : ZMod 16) 7 7 = -1 ∧ rdiv (7 : ZMod 16) 4 = 1 ∧
    rdiv (14 : ZMod 16) 4 = -1 := by decide

-- Two negative shares give a nonnegative total, so the signed wrap has opposite sign.
-- With input 5 and divisor 4 their low parts 3 and 2 also generate a low carry.
example : corr (5 : ZMod 16) 11 10 = 1 ∧ rdiv (11 : ZMod 16) 4 = -2 ∧
    rdiv (10 : ZMod 16) 4 = -2 ∧ rdiv (5 : ZMod 16) 4 = 1 := by decide

-- Exercise the promoted equation itself, not just a calculation on constant inputs.
example (x y : ZMod 16) : rdiv x 4 + rdiv y 4 + ((corr (x + y) x y * 4 +
    (if 4 ≤ x.val % 4 + y.val % 4 then 1 else 0) : ℤ) : ZMod 16) = rdiv (x + y) 4 :=
  rdiv_pow_two_add_rdiv_pow_two_add_correction 4 2 (by decide) (by decide) (x + y) x y rfl

private def carrySet (n d : ℕ) (a : ZMod n) :=
  (Finset.range n).filter fun x : ℕ => d ≤ x % d + (a - (x : ZMod n)).val % d

-- Counts depend on the low value of the secret, not its signed high bits.
example : (carrySet 16 4 0).card = 12 ∧ (carrySet 16 4 5).card = 8 ∧
    (carrySet 16 4 15).card = 0 := by decide

-- An odd divisor of a non-power-of-two modulus gives six failing shares out of eighteen.
example : (carrySet 18 3 4).card = 6 := by
  rw [carrySet, card_low_carry (by decide) (by decide)]; decide

example : let a : ZMod 18 := 4
    let bad := (Finset.range 18).filter fun x : ℕ =>
      let y := a - (x : ZMod 18)
      rdiv (x : ZMod 18) 3 + rdiv y 3 + ((corr a x y * 6 : ℤ) : ZMod 18) ≠ rdiv a 3
    (bad.card : ℚ) / 18 = 1 / 3 := by
  exact (fraction_incorrect_without_low_carry (n := 18) (d := 3) (by decide) (by decide)
    (by decide) 4).trans (by norm_num [show (4 : ZMod 18).val = 4 by rfl])

end Cslib.Crypto.PPML.ShareDivision.Tests
