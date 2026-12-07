/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Encoding.ExpGolomb

/-! # Exp-Golomb examples from ITU-T H.264 Tables 9-2 and 9-3 -/

namespace Cslib.Encoding.ExpGolomb

example :
    [encodeUnsigned 0, encodeUnsigned 1, encodeUnsigned 2, encodeUnsigned 3, encodeUnsigned 8] =
      [[true], [false, true, false], [false, true, true], [false, false, true, false, false],
        [false, false, false, true, false, false, true]] := by decide

example : decodeUnsigned [true] = some (0, []) := by decide
example : decodeUnsigned [false, true, false] = some (1, []) := by decide
example : decodeUnsigned [false, true, true] = some (2, []) := by decide
example : decodeUnsigned [false, false, true, false, false] = some (3, []) := by decide
example : decodeUnsigned [false, false, false, true, false, false, true] = some (8, []) := by decide

example : (List.range 7).map signedOfCodeNum = [0, 1, -1, 2, -2, 3, -3] := by decide

example : decodeSigned [false, true, false, false, true] = some (1, [false, true]) := by decide
example : decodeSigned [false, true, true, true, false] = some (-1, [true, false]) := by decide

-- Empty, missing delimiter, and a delimiter with too few payload bits.
example : decodeUnsigned [] = none := by decide
example : decodeUnsigned [false, false] = none := by decide
example : decodeUnsigned [false, false, true, true] = none := by decide
example : decodeSigned [false, true] = none := by decide

example (bs : List Bool) :
    decodeUnsigned bs =
      match leadingZeros bs with
      | none => none
      | some (lz, rest) =>
        if lz ≤ rest.length then
          some (2 ^ lz - 1 + Nat.ofBitsBE (rest.take lz), rest.drop lz)
        else none :=
  decodeUnsigned_eq_spec bs

example (lz : Nat) (rest : List Bool) (h : rest.length < lz) :
    decodeUnsigned (List.replicate lz false ++ true :: rest) = none := by
  rw [decodeUnsigned_eq_spec, leadingZeros_replicate]
  simp only [ite_eq_right (Nat.not_le.mpr h)]

example : leadingZeros [] = none := leadingZeros_nil

example (bs : List Bool) : leadingZeros (true :: bs) = some (0, bs) :=
  leadingZeros_cons_true bs

example (bs : List Bool) :
    leadingZeros (false :: bs) = (leadingZeros bs).map fun p => (p.1 + 1, p.2) :=
  leadingZeros_cons_false bs

example : leadingZeros [false, false, true, true, false] = some (2, [true, false]) := by decide

example : leadingZeros (List.replicate 3 false ++ true :: [false]) = some (3, [false]) :=
  leadingZeros_replicate 3 [false]

example : [false, true, true].length = [true].length + 1 + 1 :=
  leadingZeros_length [false, true, true] 1 [true] (by decide)

example (n : Nat) :
    encodeUnsigned n =
      List.replicate (Nat.log2 (n + 1)) false ++ Nat.toBitsBE (Nat.log2 (n + 1) + 1) (n + 1) :=
  encodeUnsigned_eq_spec n

example (suffix : List Bool) :
    decodeUnsigned (encodeUnsigned 63 ++ suffix) = some (63, suffix) :=
  decodeUnsigned_encodeUnsigned 63 suffix

example :
    ((decodeUnsigned [false, false, true, false, false, true, false, true, true]).bind fun p =>
      (decodeUnsigned p.2).bind fun q =>
        (decodeUnsigned q.2).map fun r => (p.1, q.1, r.1, r.2)) = some (3, 0, 2, []) := by decide

-- The payload exceeds the division-into-halves cutoff in both directions.
example : decodeUnsigned (encodeUnsigned (2 ^ 80 + 1) ++ [true]) = some (2 ^ 80 + 1, [true]) := by
  decide +kernel

example :
    ∃ lz : Nat, 2 ^ lz - 1 ≤ 2 ∧ 2 + 2 ≤ 2 ^ (lz + 1) ∧
      [false, true, true, true].length = [true].length + 2 * lz + 1 :=
  decodeUnsigned_bounds [false, true, true, true] 2 [true] (by decide)

-- Dropping successful decoding from the bounds theorem would give a false length equation.
example : ¬ ∃ lz : Nat, 2 ^ lz - 1 ≤ 0 ∧ 0 + 2 ≤ 2 ^ (lz + 1) ∧
    ([] : List Bool).length = ([] : List Bool).length + 2 * lz + 1 := by
  rintro ⟨lz, _, _, h⟩
  simp only [List.length_nil] at h
  omega

end Cslib.Encoding.ExpGolomb
