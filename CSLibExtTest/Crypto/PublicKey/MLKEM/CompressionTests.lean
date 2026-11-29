/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.PublicKey.MLKEM.Compression
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace Cslib.Crypto.PublicKey.MLKEM

-- The rational 4/7 is in [1/2, 3/2), so the compressed coefficient is 1.
private theorem compress_two : (coefficientCompression 7 1).1 2 = 1 := by
  simpa only [Int.cast_one] using
    compress_eq_of_mem_Ico (q := 7) (d := 1) (x := 2) (k := 1) (by
      norm_num [Set.mem_Ico, show (2 : ZMod 7).val = 2 by decide])

-- The rational 12/7 rounds to 2, whose residue modulo 2 is 0.
private theorem compress_six : (coefficientCompression 7 1).1 6 = 0 := by
  calc
    _ = ((2 : ℤ) : ZMod (2 ^ 1)) := compress_eq_of_mem_Ico (k := 2) (by
      norm_num [Set.mem_Ico, show (6 : ZMod 7).val = 6 by decide])
    _ = 0 := by decide

-- Compute the one-bit outputs directly from the rounding intervals, not the one-bit lemma.
private theorem decompress_zero : (coefficientCompression 7 1).2 0 = 0 := by
  simpa only [Int.cast_zero] using
    decompress_eq_of_mem_Ico (q := 7) (d := 1) (y := 0) (k := 0) (by
      norm_num [Set.mem_Ico, ZMod.val_zero])

private theorem decompress_one : (coefficientCompression 7 1).2 1 = 4 := by
  -- 7/2 is exactly the lower endpoint of the interval that rounds to 4.
  simpa only [Int.cast_ofNat] using
    decompress_eq_of_mem_Ico (q := 7) (d := 1) (y := 1) (k := 4) (by
      norm_num [Set.mem_Ico, show (1 : ZMod 2).val = 1 by decide])

-- At width zero, 6/7 rounds to 1, whose residue modulo 1 is zero.
example : (coefficientCompression 7 0).1 6 = 0 := by
  calc
    _ = ((1 : ℤ) : ZMod (2 ^ 0)) := compress_eq_of_mem_Ico (q := 7) (d := 0) (k := 1) (by
      norm_num [Set.mem_Ico, show (6 : ZMod 7).val = 6 by decide])
    _ = 0 := by decide

example : (coefficientCompression 7 0).2 0 = 0 := by
  simpa only [Int.cast_zero] using
    decompress_eq_of_mem_Ico (q := 7) (d := 0) (y := 0) (k := 0) (by
      norm_num [Set.mem_Ico, ZMod.val_zero])

-- Treat these as the canonical coefficient vectors of degree-less-than-two representatives.
example : (coefficientCompression 7 1).1 ∘ (![2, 6] : Fin 2 → ZMod 7) =
    (![1, 0] : Fin 2 → ZMod (2 ^ 1)) := by
  funext i
  fin_cases i
  · exact compress_two
  · exact compress_six

example : (coefficientCompression 7 1).2 ∘ (![1, 0] : Fin 2 → ZMod (2 ^ 1)) =
    (![4, 0] : Fin 2 → ZMod 7) := by
  funext i
  fin_cases i
  · exact decompress_one
  · exact decompress_zero

-- Client use at the standardized modulus: the tie 3329/2 rounds to 1665.
example : (coefficientCompression 3329 1).2 1 = 1665 := by
  exact (decompress_one_bit 3329).2

end Cslib.Crypto.PublicKey.MLKEM
