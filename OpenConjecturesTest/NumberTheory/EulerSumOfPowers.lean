/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import OpenConjectures.NumberTheory.EulerSumOfPowers.Statement
public import Mathlib.Tactic.NormNum
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

open OpenConjectures.NumberTheory.EulerSumOfPowers

-- Repeated summands give a legitimate positive example at exponent six.
example : (∑ _i : Fin 64, (1 : ℕ) ^ 6) = 2 ^ 6 := by norm_num
example : (∑ i : Fin 4, (![27, 84, 110, 133] i : ℕ) ^ 5) = 144 ^ 5 := by decide
example (h : euler_sum_of_like_powers_above_five) (a : Fin 5 → ℕ)
    (ha : ∀ i, 0 < a i) (hb : ∑ i, (a i) ^ 6 = 2 ^ 6) : False := by
  have impossible := h 5 6 2 (by decide) (by decide) a ha hb
  omega
