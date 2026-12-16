/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Foundations.Data.ByteCodec.Digits
import all Mathlib.Data.Nat.Digits.Lemmas -- expose `Nat.digitsAppend` for `decide`

/-! # Byte codec interoperability tests -/

namespace Cslib.ByteCodecTests

/-- Padding the original integer can produce a different list of digits than the fixed-width codec emits: three digits versus two for 70000. -/
public theorem digitsAppend_overflow :
    Nat.digitsAppend 256 2 70000 ≠ (toBytesLE 2 70000).map UInt8.toNat := by decide

example : Nat.digitsAppend 256 2 70000 = [112, 17, 1] := by decide
example : Nat.digitsAppend 256 2 (70000 % 256 ^ 2) = [112, 17] := by decide

example : (toBytesLE 2 70000).map UInt8.toNat = Nat.digitsAppend 256 2 (70000 % 256 ^ 2) :=
  map_toNat_toBytesLE 2 70000

example : (toBytesBE 0 70000).reverse.map UInt8.toNat = Nat.digitsAppend 256 0 (70000 % 256 ^ 0) :=
  map_toNat_reverse_toBytesBE 0 70000

example : ofBytesBE [255, 128] = Nat.ofDigits 256 [128, 255] :=
  ofBytesBE_eq_ofDigits _

example : ofBytesLE [128, 255] = Nat.ofDigits 256 [128, 255] :=
  ofBytesLE_eq_ofDigits _

example : toBytesBE 4 0xFF008001 = (toBytesLE 4 0xFF008001).reverse :=
  toBytesBE_eq_reverse_toBytesLE 4 0xFF008001

example : ofBytesBE [255] < 256 := ofBytesBE_lt [255]
example : ofBytesLE [255] < 256 := ofBytesLE_lt [255]

example : toBytesBE 2 (ofBytesBE [0, 128]) = [0, 128] :=
  toBytesBE_ofBytesBE [0, 128]

example : toBytesLE 2 (ofBytesLE [128, 0]) = [128, 0] :=
  toBytesLE_ofBytesLE [128, 0]

example : ofBytesBE [0, 128] = ofBytesBE [128] ∧ ([0, 128] : List UInt8) ≠ [128] := by decide
example : ofBytesLE [128, 0] = ofBytesLE [128] ∧ ([128, 0] : List UInt8) ≠ [128] := by decide

example : ofBytesBE ([1] ++ [0, 128]) = ofBytesBE [1] * 256 ^ (2 : Nat) + ofBytesBE [0, 128] :=
  ofBytesBE_append _ _

example : ofBytesLE ([128, 0] ++ [1]) = ofBytesLE [128, 0] + 256 ^ (2 : Nat) * ofBytesLE [1] :=
  ofBytesLE_append _ _

end Cslib.ByteCodecTests
