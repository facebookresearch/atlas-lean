/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Order.Fin.Tuple
import MathlibExt.Combinatorics.Additive.BoundedSubsequenceSumsNonnegativeZero

open MetaMathlibExt

private def multiplicities : Fin 3 → ℕ := ![1, 2, 2]
private def padded : Fin 3 → ℕ := Fin.cons (5 - 1 - 1 + multiplicities 0) (Fin.tail multiplicities)

-- The permitted lengths are one through four. Independent enumeration distinguishes a strict
-- lower bound from equality for consecutive terms.
example : yangChenBound padded 4 = 7 := by decide

example : boundedSubsequenceSums 1 1 (repetitionSequence ![(0 : ℤ), 1, 3] multiplicities) =
    {0, 1, 2, 3, 4, 5, 6, 7, 8} := by decide

example : yangChenBound padded 4 <
    (boundedSubsequenceSums 1 1 (repetitionSequence ![(0 : ℤ), 1, 3] multiplicities)).card :=
  by decide

example : boundedSubsequenceSums 1 1 (repetitionSequence ![(0 : ℤ), 1, 2] multiplicities) =
    {0, 1, 2, 3, 4, 5, 6} := by decide

example : ((boundedSubsequenceSums 1 1
    (repetitionSequence ![(0 : ℤ), 1, 2] multiplicities)).card : ℤ) = yangChenBound padded 4 :=
  by decide

-- When only length one is permitted, all three entries are sums, including zero.
example : yangChenBound multiplicities 1 = 3 := by decide

example : boundedSubsequenceSums 1 4 (repetitionSequence ![(0 : ℤ), 1, 3] multiplicities) =
    {0, 1, 3} := by decide

example : generalizedHFoldSumset (fun i : Fin 3 => (i.val : ℤ)) multiplicities 1 =
    {0, 1, 2} := by decide

example : ((generalizedHFoldSumset (fun i : Fin 3 => (i.val : ℤ)) multiplicities 1).card : ℤ) =
    yangChenBound multiplicities 1 := by
  exact (yangChen_card_generalizedHFoldSumset_ge_and_eq_indices multiplicities (by decide)
    1 (by decide) (by decide)).2

-- Clients can use both conclusions without enumerating sums.
example : yangChenBound padded 4 ≤
    (boundedSubsequenceSums 1 1 (repetitionSequence ![(0 : ℤ), 1, 3] multiplicities)).card :=
  (card_boundedSubsequenceSums_ge_of_nonneg_zero (m := 2) (by decide) multiplicities
    (by decide) 5 (by decide) 1 1 (by decide) (by decide) (by decide)).1
    ![1, 3] (by rw [Fin.strictMono_iff_lt_succ]; decide) (by decide)

example : ∃ b : Fin 2 → ℤ, StrictMono b ∧ (∀ i, 0 < b i) ∧
    ((boundedSubsequenceSums 1 4 (repetitionSequence (Fin.cons 0 b) multiplicities)).card : ℤ) =
      yangChenBound multiplicities 1 := by
  exact (card_boundedSubsequenceSums_ge_of_nonneg_zero (m := 2) (by decide) multiplicities
    (by decide) 5 (by decide) 1 4 (by decide) (by decide) (by decide)).2
