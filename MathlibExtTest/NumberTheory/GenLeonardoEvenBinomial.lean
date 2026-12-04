/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GenLeonardoEvenBinomial

/-! # Generalized Leonardo binomial sums with signed parameters and shifted indices -/

open MetaMathlibExt

example : (∑ i ∈ Finset.range 3, (Nat.choose 2 i : ℤ) * genLeonardo (-2) (2 * i)) = -2 := by
  have h := (genLeonardo_binomial_sum_two_mul (-2) 1 0).1
  simpa [genLeonardo] using h

example : (∑ i ∈ Finset.range 3, (Nat.choose 2 i : ℤ) * genLeonardoCompanion (-2) (2 * i)) =
    -4 := by
  simpa [genLeonardoCompanion, genLeonardo] using
    (genLeonardo_binomial_sum_two_mul (-2) 1 0).2

-- For k = 1 and r = 1 the fourth binomial row weights the indices 1, 3, 5, 7, 9.
-- Compute both sums from the sequences, independently of the binomial theorem under test.
example : (∑ i ∈ Finset.range 5, (Nat.choose 4 i : ℤ) * genLeonardo 1 (2 * i + 1)) = 384 ∧
    (∑ i ∈ Finset.range 5, (Nat.choose 4 i : ℤ) * genLeonardoCompanion 1 (2 * i + 1)) = 868 := by
  decide

-- Specializing the theorem to order four keeps the offset arbitrary in both sequences.
example (r : ℕ) :
    (∑ i ∈ Finset.range 5, (Nat.choose 4 i : ℤ) * genLeonardo 1 (2 * i + r)) =
        25 * genLeonardo 1 (4 + r) + 9 ∧
    (∑ i ∈ Finset.range 5, (Nat.choose 4 i : ℤ) * genLeonardoCompanion 1 (2 * i + r)) =
        25 * genLeonardoCompanion 1 (4 + r) + 18 := by
  exact genLeonardo_binomial_sum_two_mul 1 2 r
