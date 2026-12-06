/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.CRCRegister

/-! # Tests for the reflected CRC shift register -/

open Cslib.CodingTheory.CRC

-- The even branch shifts. The odd branch shifts and XORs the reflected generator.
example : crcBit 6 2 = 1 ∧ crcBit 6 3 = 7 := ⟨by decide, by decide⟩

example : crcBits 6 0 7 = 7 := crcBits_zero 6 7

example : crcBits 6 2 1 = crcBits 6 1 (crcBit 6 1) := crcBits_succ 6 1 1

-- A byte can reach above the register width. Its low bit enters first.
example : crcByte 6 0 8 = 4 ∧ crcByte 6 0 128 = 6 := ⟨by decide, by decide⟩

example : crcReg 6 7 [] = 7 := crcReg_nil 6 7

example : crcReg 6 1 [8, 128] = crcReg 6 (crcByte 6 1 8) [128] :=
  crcReg_cons 6 1 8 [128]

example : crcReg 6 1 ([8] ++ [128]) = crcReg 6 (crcReg 6 1 [8]) [128] :=
  crcReg_append 6 1 [8] [128]

-- Published check values for the octets of "123456789".
example : crcReg 0x8C 0 "123456789".toUTF8.data.toList = 0xA1 := by decide +kernel

example : crcReg 0xA001 0 "123456789".toUTF8.data.toList = 0xBB3D := by decide +kernel

example : 0x1F ^^^ crcReg 0x14 0x1F "123456789".toUTF8.data.toList = 0x19 := by decide +kernel

example : crcBit 6 (3 ^^^ 5) = crcBit 6 3 ^^^ crcBit 6 5 := crcBit_xor 6 3 5

example : crcBits 6 2 (3 ^^^ 5) = crcBits 6 2 3 ^^^ crcBits 6 2 5 := crcBits_xor 6 2 3 5

example : crcBits 6 3 (crcBits 6 2 5) = crcBits 6 5 5 := crcBits_add 6 3 2 5

example : crcBits 6 3 40 = 5 := crcBits_shift 6 3 5

example : crcBits 6 2 (crcBits 6 3 5 ^^^ 2) = crcBits 6 5 (5 ^^^ 16) :=
  crcBits_crcBits_xor 6 2 3 5 2

-- The high bits survive the split as a shifted term even when they exceed the generator width.
example : crcBits 6 2 29 = crcBits 6 2 1 ^^^ 7 := crcBits_split 6 2 29

example : crcBit 6 7 < 8 := crcBit_lt (w := 3) (by decide) (by decide)

example : crcBits 6 2 31 < 8 := crcBits_lt_of_lt (w := 3) (by decide) (by decide)

example : crcBits 6 2 7 < 8 := crcBits_lt (w := 3) (by decide) (by decide)

example : crcByte 6 7 255 < 8 := crcByte_lt (w := 3) (by decide) (by decide) 255

-- At width zero, even a nonzero byte is completely shifted out.
example : crcReg 0 0 [255] < 1 := crcReg_lt (w := 0) (by decide) (by decide) [255]

example :
    crcByte 0xEDB88320 (crcByte 0xEDB88320 (crcByte 0xEDB88320 (crcByte 0xEDB88320
      0x12345678 1) 2) 3) 4 =
      crcBits 0xEDB88320 32 (0x12345678 ^^^ 0x04030201) := by
  have h := crcByte4 0xEDB88320 0x12345678 1 2 3 4
  rw [h]
  rfl

example :
    crcBits 0xEDB88320 32 0x79 ^^^ crcBits 0xEDB88320 24 0x54 ^^^
      crcBits 0xEDB88320 16 0x37 ^^^ crcBits 0xEDB88320 8 0x16 =
    crcReg 0xEDB88320 0x12345678 [1, 2, 3, 4] :=
  slice4_eq_crcByte4 0xEDB88320 0x12345678 (by decide) 1 2 3 4

-- At c = 2^32 the four indices are all zero, but bit 32 survives four byte steps.
example :
    crcBits 0 32 (2 ^ 32 % 256) ^^^ crcBits 0 24 (2 ^ 32 / 256 % 256) ^^^
      crcBits 0 16 (2 ^ 32 / 65536 % 256) ^^^ crcBits 0 8 (2 ^ 32 / 16777216 % 256) ≠
    crcReg 0 (2 ^ 32) [0, 0, 0, 0] := by decide +kernel
