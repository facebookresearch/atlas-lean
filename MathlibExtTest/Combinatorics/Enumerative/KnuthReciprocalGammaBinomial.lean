/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.KnuthReciprocalGammaBinomial
import Mathlib.Tactic.NormNum

/-! # Tests for the alternating reciprocal generalized binomial sum -/

namespace MetaMathlibExt

open Finset

-- Use the natural-argument computation rule as input: its proof lives in WantedExt.
-- For n = 2, u = 1, v = 0 the left side is 1 - 2/3 + 1/6; the right side is 2/4.
example (hcast : ∀ a b : ℕ, gammaBinom a b = (a.choose b : ℂ)) :
    (∑ k ∈ range (2 + 1), (-1 : ℂ) ^ k * (Nat.choose 2 k : ℂ) *
      (gammaBinom (k + 1 + 0 + 1) (1 + 1))⁻¹) = 1 / 2 ∧
    ((1 : ℂ) + 1) / (0 + 1) * (gammaBinom (2 + 1 + 0 + 1) (0 + 1))⁻¹ = 1 / 2 := by
  have hleft (k : ℕ) : gammaBinom (k + 1 + 0 + 1) (1 + 1) = ((k + 2).choose 2 : ℂ) := by
    simpa only [Nat.cast_add, Nat.cast_ofNat, add_zero, add_assoc, one_add_one_eq_two] using
      hcast (k + 2) 2
  have hright : gammaBinom (2 + 1 + 0 + 1) (0 + 1) = 4 := by
    have h := hcast 4 1
    norm_num [Nat.choose_one_right] at h ⊢
    exact h
  constructor
  · simp only [hleft]
    norm_num [sum_range_succ, Nat.choose]
  · rw [hright]
    norm_num

-- Client: specialize to unequal parameters, so the prefactor is nontrivial.
example : (∑ k ∈ range 3, (-1 : ℂ) ^ k * (Nat.choose 2 k : ℂ) *
    (gammaBinom ((k : ℂ) + 2) 2)⁻¹) = 2 * (gammaBinom 4 1)⁻¹ := by
  have h := sum_neg_one_pow_choose_inv_gammaBinom 2 1 0 (by simp) (by simp)
  norm_num [add_assoc] at h ⊢
  exact h

end MetaMathlibExt
