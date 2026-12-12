/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.PublicKey.Lattice.HalfModulusBitDecoding
import Mathlib.Tactic.NormNum

namespace Cslib.Crypto.PublicKey.Lattice.Tests

open Cslib.Crypto.PublicKey.MLKEM
open scoped BigOperators

private theorem compress_of_val {q : ℕ} [NeZero q] {x : ZMod q} {r : ℕ} {k : ℤ}
    (hx : x.val = r) (hr : (2 : ℚ) * r / q ∈ Set.Ico ((k : ℚ) - 1 / 2) (k + 1 / 2)) :
    (coefficientCompression q 1).1 x = (k : ZMod 2) := by
  apply compress_eq_of_mem_Ico (k := k)
  simpa only [pow_one, hx] using hr

-- At width one the two bit strings are 00 and 01, and the only allowed integer error is zero.
example : (coefficientCompression 2 1).1 0 = 0 ∧ (coefficientCompression 2 1).1 1 = 1 := by
  constructor
  · exact compress_of_val (r := 0) (k := 0) (by decide) (by norm_num [Set.mem_Ico])
  · exact compress_of_val (r := 1) (k := 1) (by decide) (by norm_num [Set.mem_Ico])

-- At width three the lower tie (2) decodes to 1, and the upper tie (6) decodes to 0.
example : [0, 1, 2, 3, 4, 5, 6, 7].map ((coefficientCompression 8 1).1) =
    [0, 0, 1, 1, 1, 1, 0, 0] := by
  have htwo : ((2 : ℤ) : ZMod 2) = 0 := by decide
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
  exact ⟨compress_of_val (r := 0) (k := 0) (by decide) (by norm_num [Set.mem_Ico]),
    compress_of_val (r := 1) (k := 0) (by decide) (by norm_num [Set.mem_Ico]),
    compress_of_val (r := 2) (k := 1) (by decide) (by norm_num [Set.mem_Ico]),
    compress_of_val (r := 3) (k := 1) (by decide) (by norm_num [Set.mem_Ico]),
    compress_of_val (r := 4) (k := 1) (by decide) (by norm_num [Set.mem_Ico]),
    compress_of_val (r := 5) (k := 1) (by decide) (by norm_num [Set.mem_Ico]),
    (compress_of_val (r := 6) (k := 2) (by decide) (by norm_num [Set.mem_Ico])).trans htwo,
    (compress_of_val (r := 7) (k := 2) (by decide) (by norm_num [Set.mem_Ico])).trans htwo⟩

-- Compute the same truth tables independently from the high bits of the representatives.
example : ([0, 1] : List (ZMod 2)).map (fun x ↦ x.val.testBit 1 ^^ x.val.testBit 0) =
    [false, true] := by decide

example : ([0, 1, 2, 3, 4, 5, 6, 7] : List (ZMod 8)).map
    (fun x ↦ x.val.testBit 2 ^^ x.val.testBit 1) =
    [false, false, true, true, true, true, false, false] := by decide

-- Signed unit errors leave 0 at 1 or 7, and 4 at 5 or 3. Error +2 crosses the lower tie.
example :
    (coefficientCompression 8 1).1 (0 + ((1 : ℤ) : ZMod 8)) = 0 ∧
    (coefficientCompression 8 1).1 (0 + ((-1 : ℤ) : ZMod 8)) = 0 ∧
    (coefficientCompression 8 1).1 (4 + ((1 : ℤ) : ZMod 8)) = 1 ∧
    (coefficientCompression 8 1).1 (4 + ((-1 : ℤ) : ZMod 8)) = 1 ∧
    (coefficientCompression 8 1).1 (0 + ((2 : ℤ) : ZMod 8)) = 1 := by
  have htwo : ((2 : ℤ) : ZMod 2) = 0 := by decide
  exact ⟨compress_of_val (r := 1) (k := 0) (by decide) (by norm_num [Set.mem_Ico]),
    (compress_of_val (r := 7) (k := 2) (by decide) (by norm_num [Set.mem_Ico])).trans htwo,
    compress_of_val (r := 5) (k := 1) (by decide) (by norm_num [Set.mem_Ico]),
    compress_of_val (r := 3) (k := 1) (by decide) (by norm_num [Set.mem_Ico]),
    compress_of_val (r := 2) (k := 1) (by decide) (by norm_num [Set.mem_Ico])⟩

-- The chosen errors -2 and 3 sum to 1, not 5; the uniform bound is 2 · 3 = 6.
example : |∑ i ∈ ({1, 3} : Finset ℕ), if i = 1 then (-2 : ℤ) else 3| = 1 ∧
    (1 : ℤ) ≤ (({1, 3} : Finset ℕ).card : ℤ) * 3 := by decide

-- Both selected errors saturate the bound with the same sign.
example : |∑ _i ∈ ({1, 3} : Finset ℕ), (-3 : ℤ)| =
    (({1, 3} : Finset ℕ).card : ℤ) * 3 := by decide

-- The empty subset requires no nonnegativity hypothesis on the bound.
example : |∑ _i ∈ (∅ : Finset ℕ), (3 : ℤ)| ≤ ((∅ : Finset ℕ).card : ℤ) * (-1) := by decide

-- API client: recover a one after subtracting one at width three.
example : (coefficientCompression 8 1).1 (4 + ((-1 : ℤ) : ZMod 8)) = 1 :=
  (half_modulus_bit_decoding (ι := ℕ) (w := 3) (by decide)).2.1 true (-1) (by decide)

-- API client: the elementwise bound is vacuous, so the sum bound is 0 ≤ 0 even at B = -1.
example : |∑ _i ∈ (∅ : Finset ℕ), (3 : ℤ)| ≤ ((∅ : Finset ℕ).card : ℤ) * (-1) :=
  (half_modulus_bit_decoding (ι := ℕ) (w := 3) (by decide)).2.2.2
    ∅ (fun _ ↦ 3) (-1) (by simp)

end Cslib.Crypto.PublicKey.Lattice.Tests
