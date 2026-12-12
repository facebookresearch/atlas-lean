/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.BinaryXorEndpointBounds
import Mathlib.Tactic

open InformationTheory Real Set

namespace MathlibExtTest.InformationTheory.BinaryXorEndpointBounds

-- A fair first bit makes the output exactly fair, even at zero deficit budget.
example (q : ℝ) (hq : q ∈ Icc 0 1) :
    binEntropy ((1 / 2) * (1 - q) + q * (1 - 1 / 2)) / log 2 = 1 := by
  let s := (1 / 2) * (1 - q) + q * (1 - 1 / 2)
  have h := one_sub_binEntropy_xor_le (p := 1 / 2) (τ := 0) (by constructor <;> norm_num) hq
    (by simp [one_div, (log_pos one_lt_two).ne'])
  have h' : binEntropy s / log 2 ≤ 1 := (div_le_one (log_pos one_lt_two)).mpr binEntropy_le_log_two
  change binEntropy s / log 2 = 1
  change 1 - binEntropy s / log 2 ≤ _ at h
  linarith

-- Both biases are nonzero: (1/16)(1/32)=1/512. The upper bound is the product of two
-- input deficits times 20, not a bound on output deficit by an input deficit alone.
example : 1 - binEntropy (511 / 1024) / log 2 ≤
    20 * (1 - binEntropy (15 / 32) / log 2) * (1 - binEntropy (31 / 64) / log 2) := by
  have h := one_sub_binEntropy_xor_le (p := 15 / 32) (q := 31 / 64)
    (by constructor <;> norm_num) (by constructor <;> norm_num) le_rfl
  convert h using 3
  norm_num

-- At a low threshold where the multiplicative factor is positive, the theorem retains
-- at least half of the sum, including when the two input probabilities coincide.
example {p q : ℝ} (hp : p ∈ Icc 0 (1 / 2)) (hq : q ∈ Icc 0 (1 / 2))
    (hp' : binEntropy p / log 2 ≤ 1 / 2 ^ 18) (hq' : binEntropy q / log 2 ≤ 1 / 2 ^ 18) :
    (binEntropy p / log 2 + binEntropy q / log 2) / 2 ≤
      binEntropy (p * (1 - q) + q * (1 - p)) / log 2 := by
  have h := binEntropy_xor_ge_near_sum hp hq (τ := 1 / 2 ^ 18) (by norm_num) (by norm_num) hp' hq'
  have hlog : logb 2 (1 / (1 / 2 ^ 18)) = 18 := by
    rw [one_div_one_div, logb_pow, logb_self_eq_one one_lt_two]; norm_num
  rw [hlog] at h
  linarith only [h]

end MathlibExtTest.InformationTheory.BinaryXorEndpointBounds
