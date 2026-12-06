/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Data.Nat.Bitwise

-- Width zero, both endpoints of a nonzero width, and a mixed-bit word.
example : (0 : Nat) ^^^ (2 ^ 0 - 1) = 0 :=
  Nat.xor_two_pow_sub_one 0 0 (by decide)
example : (0 : Nat) ^^^ (2 ^ 8 - 1) = 255 :=
  Nat.xor_two_pow_sub_one 8 0 (by decide)
example : (255 : Nat) ^^^ (2 ^ 8 - 1) = 0 :=
  Nat.xor_two_pow_sub_one 8 255 (by decide)
example : (0xA5 : Nat) ^^^ (2 ^ 8 - 1) = 0x5A :=
  Nat.xor_two_pow_sub_one 8 0xA5 (by decide)
example : (256 : Nat) ^^^ (2 ^ 8 - 1) ≠ 2 ^ 8 - 1 - 256 := by decide
