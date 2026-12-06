/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.PPML.DReLUFromMSB

/-!
# Examples of the shared sign test

At width four, compare sums on both sides of the low-bit carry threshold, including a sum
that wraps to zero. At width one, the low parts are empty and the signed values are `0` and `-1`.
-/

@[expose] public section

namespace Cslib.Crypto.PPML.DReLUFromMSB

-- No carry: 2 + 3 represents +5.
private theorem five_no_carry : lowCarry 4 2 3 = false ∧ msb 4 (2 + 3) = false ∧
    toSigned 4 (2 + 3) = 5 ∧ drelu 4 (2 + 3) = true := by decide

-- The strict comparison is false at equality: 7 - 3 = 4. The sum is the signed maximum.
private theorem comparison_at_equality :
    lowCarry 4 3 4 = false ∧ toSigned 4 (3 + 4) = 7 ∧ drelu 4 (3 + 4) = true := by decide

-- With the same first share, increasing the second by one gives the minimum, -8.
private theorem minimum_with_carry : lowCarry 4 3 5 = true ∧ msb 4 (3 + 5) = true ∧
    toSigned 4 (3 + 5) = -8 ∧ drelu 4 (3 + 5) = false := by decide

-- 6 + 7 represents -3, even though both shares have clear top bits.
private theorem negative_three : lowCarry 4 6 7 = true ∧ lowBits 4 13 = 5 ∧ msb 4 13 = true ∧
    toSigned 4 (6 + 7) = -3 ∧ drelu 4 (6 + 7) = false := by decide

-- Full wrap with a low carry: the negative share -1 plus 1 represents zero.
private theorem wrap_to_zero : lowCarry 4 15 1 = true ∧ msb 4 16 = false ∧
    toSigned 4 (15 + 1) = 0 ∧ drelu 4 (15 + 1) = true := by decide

-- Full wrap without a low carry: two set top bits cancel, leaving +5.
private theorem wrap_without_low_carry :
    lowCarry 4 10 11 = false ∧ toSigned 4 (10 + 11) = 5 ∧ drelu 4 (10 + 11) = true := by
  decide

-- The local-output theorem applies to an arbitrary sharing of the comparison bit, not just
-- the sharing with party zero's comparison share fixed to false.
private theorem reconstruct_wrap (c₀ c₁ : Bool) (hc : (c₀ ^^ c₁) = true) :
    ((msb 4 15 ^^ c₀ ^^ false) ^^ (msb 4 1 ^^ c₁ ^^ true)) = drelu 4 0 :=
  reconstruct_drelu (by decide) (by decide) hc

-- The arithmetic convention still makes sense below the protocol's lower width bound.
private theorem one_bit_boundary : lowCarry 1 1 1 = false ∧ toSigned 1 1 = -1 ∧ drelu 1 1 = false ∧
    toSigned 1 (1 + 1) = 0 ∧ drelu 1 (1 + 1) = true := by decide

end Cslib.Crypto.PPML.DReLUFromMSB
