/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Omics.ConnectivityEnrichment
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Regressions for the Kolmogorov–Smirnov connectivity enrichment score -/

set_option autoImplicit false

namespace Domains.Biology.Omics.ConnectivityEnrichment.Tests

open Finset enrichmentScore

/-! ### Two genes at the top of a profile of four

`a = max (1/2 - 1/4, 2/2 - 2/4) = 1/2` and `b = max (1/4 - 0/2, 2/4 - 1/2) = 1/4`. -/

private theorem a_top : a 4 ![1, 2] = 1 / 2 := by
  apply le_antisymm
  · rw [a, sup'_le_iff]
    intro j _
    fin_cases j <;> norm_num
  · exact (le_a (1 : Fin 2)).trans' (by norm_num)

private theorem b_top : b 4 ![1, 2] = 1 / 4 := by
  apply le_antisymm
  · rw [b, sup'_le_iff]
    intro j _
    fin_cases j <;> norm_num
  · exact (le_b (0 : Fin 2)).trans' (by norm_num)

-- `a > b`, so the score is `a`.
example : enrichmentScore 4 ![1, 2] = 1 / 2 := by
  rw [enrichmentScore_eq_a (by rw [a_top, b_top]; norm_num), a_top]

-- The closed form of `a` at the top of the profile agrees: `1 - 2 / 4`.
example : a 4 ![1, 2] = 1 / 2 := by
  rw [a_eq_of_top (by norm_num) (by decide)]
  norm_num

/-! ### Two genes at the bottom of a profile of four

`a = max (1/2 - 3/4, 2/2 - 4/4) = 0` and `b = max (3/4 - 0/2, 4/4 - 1/2) = 3/4`. -/

private theorem a_bottom : a 4 ![3, 4] = 0 := by
  apply le_antisymm
  · rw [a, sup'_le_iff]
    intro j _
    fin_cases j <;> norm_num
  · exact (le_a (1 : Fin 2)).trans' (by norm_num)

private theorem b_bottom : b 4 ![3, 4] = 3 / 4 := by
  apply le_antisymm
  · rw [b, sup'_le_iff]
    intro j _
    fin_cases j <;> norm_num
  · exact (le_b (0 : Fin 2)).trans' (by norm_num)

-- `a < b`, so the score is `-b`.
example : enrichmentScore 4 ![3, 4] = -(3 / 4) := by
  rw [enrichmentScore_eq_neg_b (by rw [a_bottom, b_bottom]; norm_num), b_bottom]

-- The closed form of `b` at the bottom of the profile agrees: `1 - (2 - 1) / 4`.
example : b 4 ![3, 4] = 3 / 4 := by
  rw [b_eq_of_bottom (by norm_num) (by decide)]
  norm_num

-- The lower bound `0 ≤ a` is attained.
example : a 4 ![3, 4] ∈ Set.Ico 0 1 ∧ a 4 ![3, 4] = 0 :=
  ⟨(bounds (by decide) (by decide)).1, a_bottom⟩

/-! ### A tie

One gene of rank `1` in a profile of two: `a = 1/1 - 1/2 = 1/2` and `b = 1/2 - 0/1 = 1/2`. -/

private theorem a_tie : a 2 ![1] = 1 / 2 := by
  apply le_antisymm
  · rw [a, sup'_le_iff]
    intro j _
    fin_cases j
    norm_num
  · exact (le_a (0 : Fin 1)).trans' (by norm_num)

private theorem b_tie : b 2 ![1] = 1 / 2 := by
  apply le_antisymm
  · rw [b, sup'_le_iff]
    intro j _
    fin_cases j
    norm_num
  · exact (le_b (0 : Fin 1)).trans' (by norm_num)

-- On the tie `a = b` the score is `-b`.
example : enrichmentScore 2 ![1] = -(1 / 2) := by
  rw [enrichmentScore_eq_neg_b (by rw [a_tie, b_tie]), b_tie]

-- The lower bound `1 / s ≤ a + b` is attained.
example : a 2 ![1] + b 2 ![1] = 1 / (1 : ℕ) := by
  rw [a_tie, b_tie]
  norm_num

/-! ### The upper bound `b ≤ 1` is attained

One gene of the last rank `3` in a profile of three: `b = 3/3 - 0/1 = 1`. -/

example : b 3 ![3] = 1 := by
  apply le_antisymm
  · exact b_le_one (by decide)
  · exact (le_b (0 : Fin 1)).trans' (by norm_num)

/-! ### Three genes inside a profile of ten

`a = max (1/3 - 2/10, 2/3 - 3/10, 3/3 - 7/10) = 11/30` and
`b = max (2/10 - 0/3, 3/10 - 1/3, 7/10 - 2/3) = 1/5`. -/

private theorem a_mid : a 10 ![2, 3, 7] = 11 / 30 := by
  apply le_antisymm
  · rw [a, sup'_le_iff]
    intro j _
    fin_cases j <;> norm_num
  · exact (le_a (1 : Fin 3)).trans' (by norm_num)

private theorem b_mid : b 10 ![2, 3, 7] = 1 / 5 := by
  apply le_antisymm
  · rw [b, sup'_le_iff]
    intro j _
    fin_cases j <;> norm_num
  · exact (le_b (0 : Fin 3)).trans' (by norm_num)

example : enrichmentScore 10 ![2, 3, 7] = 11 / 30 := by
  rw [enrichmentScore_eq_a (by rw [a_mid, b_mid]; norm_num), a_mid]

-- The ranks satisfy the hypotheses of `bounds`.
example : a 10 ![2, 3, 7] ∈ Set.Ico 0 1 ∧ b 10 ![2, 3, 7] ∈ Set.Ioc 0 1 ∧
    1 / ((3 : ℕ) : ℝ) ≤ a 10 ![2, 3, 7] + b 10 ![2, 3, 7] :=
  bounds (by decide) (by decide)

end Domains.Biology.Omics.ConnectivityEnrichment.Tests
