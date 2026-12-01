/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GenLeonardoGenLeonardoBinomialAlternating
import MathlibExt.NumberTheory.GenLeonardoRecurrence

open MetaMathlibExt

-- At k = 2, n = 2 and r = 1 the two binomial sums are 16 and 38.
-- Compute the terms on both sides from the initial values and unshifted recurrences.
example :
    (∑ i ∈ Finset.range 3, (Nat.choose 2 i : ℤ) * genLeonardo 2 (i + 1)
      = genLeonardo 2 (2 * 2 + 1) - 2 * (2 ^ (2 : ℕ) - 1)) ∧
    (∑ i ∈ Finset.range 3, (Nat.choose 2 i : ℤ) * genLeonardoCompanion 2 (i + 1)
      = genLeonardoCompanion 2 (2 * 2 + 1) - 2 * 2 * (2 ^ (2 : ℕ) - 1)) := by
  constructor
  · have h₁ : genLeonardo 2 1 = 1 := genLeonardo_one 2
    have h₂ : genLeonardo 2 2 = 4 := by norm_num [genLeonardo_two]
    have h₃ : genLeonardo 2 3 = 7 := by norm_num [genLeonardo_rec 2 1, h₁, h₂]
    have h₄ : genLeonardo 2 4 = 13 := by norm_num [genLeonardo_rec 2 2, h₂, h₃]
    have h₅ : genLeonardo 2 5 = 22 := by norm_num [genLeonardo_rec 2 3, h₃, h₄]
    have hsum : (∑ i ∈ Finset.range 3, (Nat.choose 2 i : ℤ) * genLeonardo 2 (i + 1))
        = 16 := by norm_num [Finset.sum_range_succ, h₁, h₂, h₃]
    rw [hsum]
    norm_num [h₅]
  · have h₀ : genLeonardoCompanion 2 0 = -1 := by norm_num [genLeonardoCompanion_zero]
    have h₁ : genLeonardoCompanion 2 1 = 5 := by norm_num [genLeonardoCompanion_one]
    have h₂ : genLeonardoCompanion 2 2 = 8 := by
      norm_num [genLeonardoCompanion_rec 2 0, h₀, h₁]
    have h₃ : genLeonardoCompanion 2 3 = 17 := by
      norm_num [genLeonardoCompanion_rec 2 1, h₁, h₂]
    have h₄ : genLeonardoCompanion 2 4 = 29 := by
      norm_num [genLeonardoCompanion_rec 2 2, h₂, h₃]
    have h₅ : genLeonardoCompanion 2 5 = 50 := by
      norm_num [genLeonardoCompanion_rec 2 3, h₃, h₄]
    have hsum : (∑ i ∈ Finset.range 3,
        (Nat.choose 2 i : ℤ) * genLeonardoCompanion 2 (i + 1)) = 38 := by
      norm_num [Finset.sum_range_succ, h₁, h₂, h₃]
    rw [hsum]
    norm_num [h₅]

example :
    (∑ i ∈ Finset.range 3, (Nat.choose 2 i : ℤ) * genLeonardo 2 (i + 1)
      = genLeonardo 2 5 - 6) ∧
    (∑ i ∈ Finset.range 3, (Nat.choose 2 i : ℤ) * genLeonardoCompanion 2 (i + 1)
      = genLeonardoCompanion 2 5 - 12) :=
  genLeonardo_binomial_sum 2 2 1
