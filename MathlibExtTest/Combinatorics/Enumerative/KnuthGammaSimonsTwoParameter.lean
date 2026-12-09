/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.KnuthGammaSimonsTwoParameter
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.NormNum

open Finset MetaMathlibExt

private lemma gammaBinom_test_nat (n k : ℕ) (hk : k ≤ n) :
    gammaBinom n k = (n.choose k : ℂ) := by
  rw [gammaBinom, show (n : ℂ) - k = ((n - k : ℕ) : ℂ) from (Nat.cast_sub hk).symm,
    Complex.Gamma_nat_eq_factorial, Complex.Gamma_nat_eq_factorial,
    Complex.Gamma_nat_eq_factorial, Nat.cast_choose ℂ hk]

-- With degree one and unequal parameters the zeroth terms have opposite signs, and the
-- first terms have different weights (1 on the left and -3 on the right). Neither sum is zero.
example :
    (∑ k ∈ range 2, (-1) ^ (1 - k) * ((1 : ℕ).choose k : ℂ) / 2 ^ (2 * k) *
      ((1 + k).choose k : ℂ) * gammaBinom 2 1 * gammaBinom (2 * k) ((2 * k) / 2) *
      (gammaBinom ((2 * k + 2) / 2) 1)⁻¹) = -1 ∧
    (∑ k ∈ range 2, (-1) ^ k * ((1 : ℕ).choose k : ℂ) / 2 ^ (2 * k) *
      ((1 + k).choose k : ℂ) * gammaBinom 0 0 * gammaBinom (2 * k + 2) ((2 * k + 2) / 2) *
      (gammaBinom ((2 * k + 2) / 2) 0)⁻¹) = -1 := by
  have h := simons_two_param_gammaBinom 1 0 2 (by norm_num) (by norm_num)
  have h01 : gammaBinom 0 0 = 1 := by
    simpa using gammaBinom_test_nat 0 0 (by decide)
  have h10 : gammaBinom 1 0 = 1 := by
    simpa using gammaBinom_test_nat 1 0 (by decide)
  have h21 : gammaBinom 2 1 = 2 := by
    simpa using gammaBinom_test_nat 2 1 (by decide)
  have h22 : gammaBinom 2 0 = 1 := by
    simpa using gammaBinom_test_nat 2 0 (by decide)
  have h42 : gammaBinom 4 2 = 6 := by
    simpa [Nat.choose] using gammaBinom_test_nat 4 2 (by decide)
  have hs : (∑ k ∈ range 2, (-1) ^ k * ((1 : ℕ).choose k : ℂ) / 2 ^ (2 * k) *
      ((1 + k).choose k : ℂ) * gammaBinom 0 0 * gammaBinom (2 * k + 2) ((2 * k + 2) / 2) *
      (gammaBinom ((2 * k + 2) / 2) 0)⁻¹) = -1 := by
    norm_num [sum_range_succ, Nat.choose, h01, h10, h21, h22, h42]
  constructor
  · refine Eq.trans ?_ hs
    simpa only [Complex.ofReal_zero, Complex.ofReal_ofNat, div_self (two_ne_zero : (2 : ℂ) ≠ 0),
      div_zero, zero_div, add_zero, zero_add] using h
  · exact hs
