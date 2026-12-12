/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.PublicKey.Assumptions.SparseErrorLPN

/-!
# Tests for the sparse-error LPN model

At `p = 5`, `ℓ = 4` and `δ = 1/2` the rate is `r = 1/2`, so the zero coordinate gets mass from
both branches (`1 - r + r/5 = 3/5`) and a nonzero coordinate gets `r/5 = 1/10`. The encoding of
a one-entry transcript over `ZMod 3` with bit width `2` is pinned bit by bit.
-/

@[expose] public section

namespace CSLibExtTest.Crypto.SparseErrorLPN

open Cslib.Crypto.SparseErrorLPN
open scoped ENNReal

theorem rate_four_half : ((4 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 2 := by
  rw [show ((4 : ℕ) : ℝ) = (2 : ℝ) ^ (2 : ℝ) by rw [Real.rpow_two]; norm_num,
    ← Real.rpow_mul (by norm_num), show (2 : ℝ) * -(1 / 2) = -1 by norm_num, Real.rpow_neg_one]
  norm_num

theorem inv_five : ((5 : ℕ) : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 5) := by
  rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
  norm_num

/-- The zero coordinate gets mass from both branches. -/
example : errorMass 5 4 (1 / 2) 0 = ENNReal.ofReal (3 / 5) := by
  unfold errorMass
  split_ifs with h
  · rw [rate_four_half, inv_five, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub _ (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  · exact absurd rfl h

/-- A nonzero coordinate gets mass only from the uniform branch. -/
example : errorMass 5 4 (1 / 2) 1 = ENNReal.ofReal (1 / 10) := by
  unfold errorMass
  split_ifs with h
  · exact absurd h (by decide)
  · rw [zero_add, rate_four_half, inv_five, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num

/-- Headers `ℓ = 1`, `n = 1` and width `2`, then `p = 3`, the entry `1` and the output `2`, each
least significant bit first. -/
example :
    encodeTranscript 3 2 1 1 (Matrix.of fun _ _ => (1 : ZMod 3), fun _ => (2 : ZMod 3)) =
      [true, false, true, false, true, true, false, true, true, true, false, false, true] := by
  decide

end CSLibExtTest.Crypto.SparseErrorLPN
