/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Enumerative.KnuthGammaBernstein

/-! # Regression for Adegoke's even-index transform of the left exponents -/

open Finset MetaMathlibExt

-- At v = 0 the degree-zero and degree-one weights are both 1 (before the alternating sign).
private lemma weights_at_zero : gammaBinom 0 0 = 1 ∧
    (1 / 2 : ℂ) * gammaBinom 2 1 * (gammaBinom 1 0)⁻¹ = 1 := by
  have h0 : gammaBinom 0 0 = 1 := by simpa using gammaBinom_natCast 0 0
  have h21 : gammaBinom 2 1 = 2 := by simpa [Nat.choose] using gammaBinom_natCast 2 1
  have h10 : gammaBinom 1 0 = 1 := by simpa using gammaBinom_natCast 1 0
  exact ⟨h0, by norm_num [h21, h10]⟩

-- The polynomial identity is 2 + (1 + t) = 3 + t. The nonzero degree-one term on the left
-- of that identity has odd exponent and drops out, but the shifted degree-one term contributes -1.
private def f (k : ℕ) : ℂ := if k = 0 then 2 else 1
private def g (k : ℕ) : ℂ := if k = 0 then 3 else 1

example : (∑ k ∈ Icc 0 1, g k * (-1) ^ k / 2 ^ k *
    gammaBinom (2 * k + 0) ((2 * k + 0) / 2) * (gammaBinom (k + 0) (0 / 2))⁻¹) = 2 := by
  rw [show Icc 0 1 = {0, 1} by decide]
  norm_num [g, weights_at_zero.1]
  linear_combination -weights_at_zero.2

example : (∑ k ∈ Icc ((0 + 1) / 2) (1 / 2),
    (-1) ^ (2 * k) * f (2 * k) / 2 ^ (2 * k) *
      gammaBinom ((2 * k : ℕ) : ℂ) ((2 * k : ℕ) / (2 : ℂ)) *
      (gammaBinom (((2 * k : ℕ) + 0) / 2) (0 / 2))⁻¹) = 2 := by
  norm_num [f, weights_at_zero.1]

example :
    ∑ k ∈ Icc 0 1, g k * (-1) ^ k / 2 ^ k * gammaBinom (2 * k + 0) ((2 * k + 0) / 2) *
      (gammaBinom (k + 0) (0 / 2))⁻¹ =
    ∑ k ∈ Icc ((0 + 1) / 2) (1 / 2),
      (-1) ^ (2 * k) * f (2 * k) / 2 ^ (2 * k) *
        gammaBinom ((2 * k : ℕ) : ℂ) ((2 * k : ℕ) / (2 : ℂ)) *
        (gammaBinom (((2 * k : ℕ) + 0) / 2) (0 / 2))⁻¹ := by
  apply sum_gammaBinom_of_binomial_poly_identity_p_even 0 1 0 1 f g id id
  · intro t
    rw [show Icc 0 1 = {0, 1} by decide]
    norm_num [f, g]
    ring
  · intro j _
    exact even_two_mul j
  · intro j _
    exact odd_two_mul_add_one j
  · norm_num
