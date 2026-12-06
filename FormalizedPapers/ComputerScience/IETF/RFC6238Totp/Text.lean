/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-!
# Text helpers

Strings are lists of characters, one per octet; the codes are ASCII digits.
-/

namespace Rfc6238.Totp

/-- The characters of an ASCII string literal, one per octet. -/
def lit (s : String) : List Char := s.toUTF8.data.toList.map fun b => Char.ofNat b.toNat

/-- Left-pad with `c` to length `n`. -/
def padLeft (n : Nat) (c : Char) (s : List Char) : List Char :=
  List.replicate (n - s.length) c ++ s

/-- Decimal digits without leading zeros. -/
def decimal (n : Nat) : List Char := Nat.toDigits 10 n

end Rfc6238.Totp
