/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.CentralBinomEvenHarmonicRecurrence
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

open Finset MetaMathlibExt

local notation "evenH" => (fun k : ℕ => harmonic (2 * k))
local notation "c₂" => ((Nat.centralBinom 2 : ℚ) / 4 ^ (2 : ℕ))

-- At n = 2 the nonzero summands for r = 0 are 3/4 and 25/32.
example : centralBinomPowSum evenH 0 2 = c₂ * (5 * harmonic 4 - 9) + 1 := by
  norm_num [centralBinomPowSum_succ, centralBinomPowSum_zero, harmonic_succ, Nat.centralBinom,
    Nat.choose]

-- Check the recurrence directly at r = 2, where the harmonic tail has one term.
example : 5 * centralBinomPowSum evenH 2 2 =
    (2 : ℚ) ^ (2 : ℕ) * c₂ * (5 * harmonic 4 + 2 + 3 / 2) + 1 -
      3 / 2 * centralBinomPowSum 1 2 2 +
      2 * (∑ j ∈ Icc 1 (2 - 1), ((2 : ℕ).choose (j + 1) : ℚ) * (-1) ^ (j + 1) *
        centralBinomPowSum evenH (2 - j) 2) -
      ∑ j ∈ range 3, ((3 : ℕ).choose j : ℚ) * (-1) ^ (2 - j) * centralBinomPowSum 1 j 2 := by
  norm_num [show (2 : ℕ) - 1 = 1 by decide, Icc_self, sum_range_succ, centralBinomPowSum_succ,
    centralBinomPowSum_zero, harmonic_succ, Nat.centralBinom, Nat.choose]

-- The r = 1 closed form gives the sum of 3/4 and 25/16, computed independently.
example : centralBinomPowSum evenH 1 2 = 1 / 9 * c₂ * (30 * harmonic 4 + 1) - 1 / 3 := by
  norm_num [centralBinomPowSum_succ, centralBinomPowSum_zero, harmonic_succ, Nat.centralBinom,
    Nat.choose]

-- A client of the recurrence at r = 1, with an empty harmonic tail.
example : centralBinomPowSum evenH 1 2 = 37 / 16 := by
  have h := (centralBinomPowSum_harmonic_two_mul_recursion 2).2.1 1 le_rfl
  generalize centralBinomPowSum evenH 1 2 = s at h ⊢
  norm_num [Icc_eq_empty_of_lt (by decide : (0 : ℕ) < 1), sum_range_succ, centralBinomPowSum_succ,
    centralBinomPowSum_zero, harmonic_succ, Nat.centralBinom, Nat.choose] at h
  linear_combination h / 3
