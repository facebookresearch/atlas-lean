/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.KnuthWeightedAlternatingGammaBinomial
import Mathlib.Tactic.NormNum

open Finset MetaMathlibExt

private theorem inv_gammaBinom_nat (n k : ℕ) (hk : k ≤ n) :
    (gammaBinom (n : ℂ) (k : ℂ))⁻¹ =
      (k.factorial : ℂ) * ((n - k).factorial : ℂ) / (n.factorial : ℂ) := by
  rw [inv_gammaBinom, ← Nat.cast_sub hk, Complex.Gamma_nat_eq_factorial,
    Complex.Gamma_nat_eq_factorial, Complex.Gamma_nat_eq_factorial]

private theorem inv_gammaBinom_00 : (gammaBinom 0 0)⁻¹ = 1 := by
  simpa using inv_gammaBinom_nat 0 0 (by decide)

private theorem inv_gammaBinom_10 : (gammaBinom 1 0)⁻¹ = 1 := by
  simpa using inv_gammaBinom_nat 1 0 (by decide)

private theorem inv_gammaBinom_20 : (gammaBinom 2 0)⁻¹ = 1 := by
  norm_num [Nat.factorial] at ⊢
  simpa [Nat.factorial] using inv_gammaBinom_nat 2 0 (by decide)

private theorem inv_gammaBinom_11 : (gammaBinom 1 1)⁻¹ = 1 := by
  simpa using inv_gammaBinom_nat 1 1 (by decide)

private theorem gammaBinom_00 : gammaBinom 0 0 = 1 := by
  simpa only [inv_inv, inv_one] using congrArg Inv.inv inv_gammaBinom_00

private theorem gammaBinom_21 : gammaBinom 2 1 = 2 := by
  have h := congrArg Inv.inv (inv_gammaBinom_nat 2 1 (by decide))
  norm_num [Nat.factorial] at h ⊢
  exact h

private theorem gammaBinom_42 : gammaBinom 4 2 = 6 := by
  have h := congrArg Inv.inv (inv_gammaBinom_nat 4 2 (by decide))
  norm_num [Nat.factorial] at h ⊢
  exact h

-- At n = 2 and v = 0 the signed terms are 4, -4 and 3/2.
example :
    (∑ k ∈ range (2 + 1), (-1 : ℂ) ^ k * ((2 : ℕ).choose k : ℂ) * 2 ^ 2 / 2 ^ (2 * k) *
        gammaBinom (2 * k + (0 : ℝ)) ((2 * k + (0 : ℝ)) / 2) *
        (gammaBinom (k + (0 : ℝ)) ((0 : ℝ) / 2))⁻¹) = 3 / 2 := by
  norm_num [sum_range_succ, Nat.choose, gammaBinom_00, gammaBinom_21, gammaBinom_42,
    inv_gammaBinom_00, inv_gammaBinom_10, inv_gammaBinom_20]

-- On the even side the terms are 1 and 1/2.
example :
    (∑ k ∈ range (2 / 2 + 1), ((2 : ℕ).choose (2 * k) : ℂ) / 2 ^ (2 * k) *
      ((2 * k).choose k : ℂ) * (gammaBinom ((2 * k + (0 : ℝ)) / 2) k)⁻¹) = 3 / 2 := by
  norm_num [sum_range_succ, Nat.choose, inv_gammaBinom_00, inv_gammaBinom_11]

-- The two sums have just their constant terms at n = 0.
example : gammaBinom 0 0 * (gammaBinom 0 0)⁻¹ = 1 ∧ (gammaBinom 0 0)⁻¹ = 1 := by
  simp [gammaBinom_00]

example := sum_neg_one_pow_choose_two_pow_gammaBinom 2 0 (by norm_num)
