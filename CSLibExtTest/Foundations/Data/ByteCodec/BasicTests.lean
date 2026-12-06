/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Foundations.Data.ByteCodec.Basic

/-! # Executable fixed-width byte codec and reader tests -/

namespace Cslib.ByteCodecTests

example : toBytesBE 0 70000 = [] ∧ toBytesLE 0 70000 = [] := by decide
example : ofBytesBE [] = 0 ∧ ofBytesLE [] = 0 := by decide

example : toBytesBE 1 255 = [255] ∧ toBytesLE 1 255 = [255] := by decide
example : toBytesBE 1 256 = [0] ∧ toBytesLE 1 256 = [0] := by decide

example : toBytesBE 2 70000 = [17, 112] ∧ toBytesLE 2 70000 = [112, 17] := by decide
example : (toBytesBE 2 70000).length = 2 ∧ (toBytesLE 2 70000).length = 2 := by decide
example : ofBytesBE (toBytesBE 2 70000) = 4464 ∧ ofBytesLE (toBytesLE 2 70000) = 4464 := by decide

example : toBytesBE 4 0x01020304 = [1, 2, 3, 4] ∧ toBytesLE 4 0x01020304 = [4, 3, 2, 1] := by decide
example : ofBytesBE [1, 2, 3, 4] = 0x01020304 ∧ ofBytesLE [4, 3, 2, 1] = 0x01020304 := by decide

example : toBytesBE 2 1 = [0, 1] ∧ toBytesLE 2 1 = [1, 0] := by decide
example : toBytesBE 8 0xFF00800102030405 = [255, 0, 128, 1, 2, 3, 4, 5] := by decide
example : toBytesLE 8 0xFF00800102030405 = [5, 4, 3, 2, 1, 128, 0, 255] := by decide
example : ofBytesBE (toBytesBE 8 0xFFFFFFFFFFFFFFFF) = 0xFFFFFFFFFFFFFFFF := by decide
example : ofBytesLE (toBytesLE 8 0xFFFFFFFFFFFFFFFF) = 0xFFFFFFFFFFFFFFFF := by decide
example : toBytesBE 8 (2 ^ 64) = List.replicate 8 0 ∧
    toBytesLE 8 (2 ^ 64) = List.replicate 8 0 := by decide

example : ofBytesBE (toBytesBE 2 65536) = 0 := ofBytesBE_toBytesBE 2 65536
example : ofBytesLE (toBytesLE 2 65536) = 0 := ofBytesLE_toBytesLE 2 65536
example : ofBytesBE (toBytesBE 2 65535) = 65535 := ofBytesBE_toBytesBE_of_lt (by decide)
example : ofBytesLE (toBytesLE 2 65535) = 65535 := ofBytesLE_toBytesLE_of_lt (by decide)
example : (toBytesBE 2 0x8001).foldl (fun acc b => acc * 256 + b.toNat) 255 = 0xFF8001 :=
  foldl_toBytesBE 2 0x8001 255

example : readBytesBE 2 (toBytesBE 2 70000 ++ [255, 128]) = some (4464, [255, 128]) := by decide
example : readBytesBE 2 (toBytesBE 2 65535 ++ [255, 128]) = some (65535, [255, 128]) :=
  readBytesBE_toBytesBE_append_of_lt _ (by decide)
example : readBytesBE 0 [255, 128] = some (0, [255, 128]) := by decide
example : readBytesBE 2 [255, 128] = some (65408, []) := by decide

example : readBytesBE 1 [] = none := by decide
example : readBytesBE 2 [255] = none := readBytesBE_eq_none_iff.mpr (by decide)
example : readBytesBE 2 [255, 128] ≠ none := fun h =>
  (by decide : ¬ ([255, 128] : List UInt8).length < 2) (readBytesBE_eq_none_iff.mp h)
example : readBytesBE 0 [] = some (0, []) := by decide

example : (readBytesBE 2 (([1, 2] ++ toBytesBE 2 65535 ++ [128]).drop 2)).map Prod.fst =
    some 65535 :=
  readBytesBE_toBytesBE_at_offset [1, 2] [128] (by decide)

example : readBytesBE 2 ([0, 128] ++ [255]) = some (128, [255]) :=
  readBytesBE_append [0, 128] [255]

example : readBytesBE 2 (toBytesBE 2 70000 ++ [255]) = some (4464, [255]) :=
  readBytesBE_toBytesBE_append 2 70000 [255]

end Cslib.ByteCodecTests
