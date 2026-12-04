/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.PublicKey.MLKEM.NegacyclicCoefficients
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests of ML-KEM compression on negacyclic coefficient vectors

Compressing the element with a given coefficient vector compresses that vector entrywise. At
`q = 7` and `d = 1`, decompressing the bits `(0, 1)` gives the element with coefficients `(0, 4)`,
as `7/2` rounds up to `4`.
-/

namespace Cslib.Crypto.PublicKey.MLKEM

example {q n : ℕ} [NeZero q] [NeZero n] (d : ℕ) (c : Fin n → ZMod q) :
    compressPolynomial d (NeZero.pos n) ((NegacyclicRing.coeffEquiv (ZMod q) n).symm c) =
      (coefficientCompression q d).1 ∘ c := by
  rw [compressPolynomial_eq_comp_coeffEquiv, LinearEquiv.apply_symm_apply]

example : NegacyclicRing.coeffEquiv (ZMod 7) 2
    (decompressPolynomial 1 (![0, 1] : Fin 2 → ZMod (2 ^ 1))) = ![0, 4] := by
  rw [coeffEquiv_decompressPolynomial]
  ext i
  fin_cases i
  · change (coefficientCompression 7 1).2 0 = 0
    simpa only [Int.cast_zero] using
      decompress_eq_of_mem_Ico (q := 7) (d := 1) (y := 0) (k := 0) (by
        norm_num [Set.mem_Ico, ZMod.val_zero])
  · change (coefficientCompression 7 1).2 1 = 4
    simpa only [Int.cast_ofNat] using
      decompress_eq_of_mem_Ico (q := 7) (d := 1) (y := 1) (k := 4) (by
        norm_num [Set.mem_Ico, show (1 : ZMod 2).val = 1 by decide])

end Cslib.Crypto.PublicKey.MLKEM
