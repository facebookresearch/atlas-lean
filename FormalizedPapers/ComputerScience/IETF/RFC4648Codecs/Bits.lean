/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC4648Codecs.Tactic
import FormalizedPapers.ComputerScience.IETF.RFC9000QuicCodec.Arith
/-!
# Bit-operation identities on `Nat`

The models keep the C++ shifts, masks and `|` as written; these identities turn them into
arithmetic that `omega_nc` handles.
-/

namespace FollyCodec

/-- `(a << k) | b` is `a * 2^k + b` when `b` fits in `k` bits. -/
theorem shl_or (a b k : Nat) (h : b < 2 ^ k) : a <<< k ||| b = a * 2 ^ k + b := by
  rw [← Nat.shiftLeft_add_eq_or_of_lt h, Nat.shiftLeft_eq]

theorem and_63 (x : Nat) : x &&& 0x3f = x % 64 := Quic.Arith.and_two_pow_sub_one x 6
theorem and_15 (x : Nat) : x &&& 0xf = x % 16 := Quic.Arith.and_two_pow_sub_one x 4
theorem and_3 (x : Nat) : x &&& 0x3 = x % 4 := Quic.Arith.and_two_pow_sub_one x 2

/-- The OR of two values below `2^n` stays below `2^n`. -/
theorem or_lt (a b n : Nat) (ha : a < 2 ^ n) (hb : b < 2 ^ n) : a ||| b < 2 ^ n :=
  Nat.or_lt_two_pow ha hb

/-- OR with `0xff` gives `0xff` for every byte. -/
theorem or_ff (a : Nat) (h : a < 256) : a ||| 0xff = 0xff := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, show (0xff : Nat) = 2 ^ 8 - 1 from rfl, Quic.Arith.testBit_two_pow_sub_one]
  by_cases hi : i < 8
  · simp [hi]
  · have : a.testBit i = false := by
      apply Nat.testBit_lt_two_pow
      have h8 : a < 2 ^ 8 := h
      exact Nat.lt_of_lt_of_le h8 (Nat.pow_le_pow_right (by decide) (by omega_nc))
    simp [hi, this]

theorem ff_or (a : Nat) (h : a < 256) : 0xff ||| a = 0xff := by
  rw [Nat.or_comm]; exact or_ff a h

end FollyCodec
