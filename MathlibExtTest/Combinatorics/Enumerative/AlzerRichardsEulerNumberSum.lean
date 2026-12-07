/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.AlzerRichardsEulerNumberSum

open Finset MetaMathlibExt
open MathlibExt.Analysis.Ramanujan.Part1Ch5.Entry10bEuleriansymmetry

private def T (k i : ℕ) : ℚ :=
  (∑ j ∈ range (k + 1), (k.choose j : ℚ) * ((k : ℚ) - 2 * j) ^ i) / 2 ^ k

private theorem hT (k i : ℕ) :
    T k i = (∑ j ∈ range (k + 1), (k.choose j : ℚ) * ((k : ℚ) - 2 * j) ^ i) / 2 ^ k := rfl

-- n = 2 with E_0 = 1 and E_2 = -1: the right-hand side is binom(3, 2) T(1, 2) + T(2, 2) = 5.
example : ∑ k ∈ range (2 + 1), (((2 + 1).choose (k + 1) : ℕ) : ℚ) * T k 2 = 5 := by
  have h := sum_eulerNumber_mul_sum_centralPowerSum (n := 2) (by norm_num) T hT
  have hE : chapter5EulerEven 1 = -1 := by
    rw [chapter5EulerEven_step 1 one_ne_zero]
    simp [chapter5EulerEven_zero]
  rw [← h]
  simp only [sum_range_succ, sum_range_zero, hE, T]
  norm_num [Nat.choose, chapter5EulerEven_zero]

-- The odd case n = 3 has E_3 = 0, and both sides vanish.
example :
    ∑ k ∈ range 3, ((3 : ℕ).choose k : ℚ) *
        ((if k % 2 = 1 then 0 else chapter5EulerEven (k / 2) : ℤ) : ℚ) *
        ∑ ν ∈ range (3 + 2), (((3 + 1).choose ν : ℕ) : ℚ) * T ν (3 - k) +
      (2 ^ (3 + 1) - 1) * ((if 3 % 2 = 1 then 0 else chapter5EulerEven (3 / 2) : ℤ) : ℚ) =
    ∑ k ∈ range (3 + 1), (((3 + 1).choose (k + 1) : ℕ) : ℚ) * T k 3 :=
  sum_eulerNumber_mul_sum_centralPowerSum (n := 3) (by norm_num) T hT
