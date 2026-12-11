/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.Combinatorics.Coding.BoundedWeightSeparatedCodes
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-! # Ternary bounded-weight codes -/

namespace MathlibExtTest.Combinatorics.Coding.BoundedWeightSeparatedCodes

open MathlibExt.Combinatorics.Coding.BoundedWeightSeparatedCodes Finset Real

-- With nonzero mass 1/3 the two nonzero symbols each have probability 1/6. Two independent
-- ternary draws disagree with probability 1/2, not the binary value 4/9.
example : disagreement 3 (1 / 3) = 1 / 2 := by norm_num [disagreement]

-- At length three, the three unit vectors are all in the radius-one ball about zero
-- and each pair has distance exactly two.
private def units : Finset (Fin 3 → Fin 3) := {![1, 0, 0], ![0, 1, 0], ![0, 0, 1]}
example : units.card = 3 ∧ (∀ x ∈ units, hammingNorm x = 1) ∧
    ∀ x ∈ units, ∀ y ∈ units, x ≠ y → hammingDist x y = 2 := by decide +kernel

-- Nonvacuous finite criterion: the two union terms sum to 12 exp(-13) < 1.
example : ∃ C : Finset (Fin 234 → Fin 3), C.card = 3 ∧
    (∀ x ∈ C, (hammingNorm x : ℝ) ≤ 117) ∧
    ∀ x ∈ C, ∀ y ∈ C, x ≠ y → (78 : ℝ) ≤ hammingDist x y := by
  have h : 12 * exp (-13) < 1 := by
    rw [exp_neg, ← div_eq_mul_inv, div_lt_one (exp_pos _)]
    linarith [add_one_le_exp (13 : ℝ)]
  have hs : (3 : ℝ) * exp (-2 * (1 / 2 - 1 / 3) ^ 2 * 234) +
      3 ^ 2 * exp (-2 * (1 / 6) ^ 2 * 234) < 1 := by
    norm_num; linarith
  have hc := exists_bounded_code (Fin 3) (by decide) (n := 234) (M := 3) (by decide)
    (u := 1 / 3) (ρ := 1 / 2) (η := 1 / 6) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [disagreement]) (by simpa using hs)
  norm_num [disagreement] at hc ⊢
  exact hc

end MathlibExtTest.Combinatorics.Coding.BoundedWeightSeparatedCodes
