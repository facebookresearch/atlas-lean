/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.ColoredSchreierMultisetCount

open MetaMathlibExt

-- At n = 5, the singleton and the two colors of 4 give the three choices.
example : coloredSchreierMultisetCount 2 2 5 =
    (∑ k ∈ Finset.Icc 1 ((5 * 2 + 1) / (2 * 2 + 1)), ((5 - k * 2) * 2).choose (k - 1)) ∧
    coloredSchreierMultisetCount 2 2 5 = 3 := by
  simp only [coloredSchreierMultisetCount_eq_sum_powersetCard _ _ (by decide : 1 ≤ (2 : ℕ))]
  decide

-- At the recurrence threshold n = 6, the term at n = 1 vanishes (1 < p).
example : coloredSchreierMultisetCount 2 2 6 =
    (∑ i ∈ Finset.range 3, (2 : ℕ).choose i * coloredSchreierMultisetCount 2 2 (6 - 1 - i * 2)) ∧
    coloredSchreierMultisetCount 2 2 6 = 5 := by
  simp only [coloredSchreierMultisetCount_eq_sum_powersetCard _ _ (by decide : 1 ≤ (2 : ℕ))]
  decide

-- At n = 7 all three terms contribute: 5 + 2 * 1 + 1 = 8.
example : coloredSchreierMultisetCount 2 2 7 =
    (∑ i ∈ Finset.range 3, (2 : ℕ).choose i * coloredSchreierMultisetCount 2 2 (7 - 1 - i * 2)) ∧
    coloredSchreierMultisetCount 2 2 7 = 8 := by
  simp only [coloredSchreierMultisetCount_eq_sum_powersetCard _ _ (by decide : 1 ≤ (2 : ℕ))]
  decide

example : coloredSchreierMultisetCount 2 2 6 =
    ∑ i ∈ Finset.range 3, (2 : ℕ).choose i * coloredSchreierMultisetCount 2 2 (6 - 1 - i * 2) :=
  (coloredSchreierMultisetCount_formula_and_recurrence (by decide) (by decide)).2 6 (by decide)
