/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.DigitalGoodsBenchmark
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MathlibExtTest.GameTheory.MechanismDesign.DigitalGoodsBenchmark

open MathlibExt.GameTheory.MechanismDesign.DigitalGoods

private theorem winners_944 (p : ℝ) : (winners ![(9 : ℝ), 4, 4] p : ℝ) =
    (if p ≤ 9 then 1 else 0) + (if p ≤ 4 then 1 else 0) + (if p ≤ 4 then 1 else 0) := by
  rw [winners_eq_sum, Fin.sum_univ_three]
  rfl

private theorem two_le_winners_944 (p : ℝ) : 2 ≤ winners ![(9 : ℝ), 4, 4] p ↔ p ≤ 4 := by
  rw [← Nat.cast_le (α := ℝ), winners_944]
  by_cases h4 : p ≤ 4
  · have h9 : p ≤ 9 := by linarith
    norm_num [h4, h9]
  · by_cases h9 : p ≤ 9 <;> norm_num [h4, h9]

/-! The bids `(9, 4, 4)`: `F⁽²⁾ = 12` by selling three copies at `4`, not the welfare `17`. -/

example : F2 ![(9 : ℝ), 4, 4] = 12 := by
  apply benchmark_eq_of (by norm_num)
  · intro i hi
    fin_cases i
    · exact absurd ((two_le_winners_944 _).mp hi) (by norm_num)
    all_goals
      change priceRevenue _ 4 ≤ 12
      rw [priceRevenue, winners_944]
      norm_num
  · right
    refine ⟨1, (two_le_winners_944 _).mpr (by norm_num), ?_⟩
    change priceRevenue _ 4 = 12
    rw [priceRevenue, winners_944]
    norm_num

example : welfare ![(9 : ℝ), 4, 4] = 17 := by
  rw [welfare, Fin.sum_univ_three]
  norm_num

-- A price that is not a bid: `3.5` sells three copies and earns `10.5 ≤ F⁽²⁾`.
example : priceRevenue ![(9 : ℝ), 4, 4] 3.5 = 10.5 := by
  rw [priceRevenue, winners_944]
  norm_num

example : priceRevenue ![(9 : ℝ), 4, 4] 3.5 ≤ F2 ![(9 : ℝ), 4, 4] :=
  priceRevenue_le_benchmark _ ((two_le_winners_944 _).mpr (by norm_num))

-- The price `9` sells one copy: it counts for `F` but not for `F⁽²⁾`.
example : ¬ 2 ≤ winners ![(9 : ℝ), 4, 4] 9 := by
  rw [two_le_winners_944]
  norm_num

/-! Two bids: `F⁽²⁾` is twice the lower bid, for the frontier profile `(10, 3)` and for ties. -/

example : F2 ![(10 : ℝ), 3] = 6 := by
  rw [F2_fin_two (by norm_num) (by norm_num)]
  norm_num

example : F2 ![(5 : ℝ), 5] = 10 := by
  rw [F2_fin_two (by norm_num) (by norm_num)]
  norm_num

example : F2 ![(10 : ℝ), 0] = 0 := by
  rw [F2_fin_two (by norm_num) le_rfl]
  norm_num

/-! Signed bids: the outside option `0` wins when every price selling to at least `k` bidders
yields negative revenue. For `(-1, -1)`, price `-1` sells to both bidders and attains `-2`,
while `F⁽²⁾ = 0` and `F = 0`. -/

private theorem winners_neg1 (p : ℝ) : (winners ![(-1 : ℝ), -1] p : ℝ) =
    (if p ≤ -1 then 1 else 0) + (if p ≤ -1 then 1 else 0) := by
  rw [winners_eq_sum, Fin.sum_univ_two]
  rfl

example : 2 ≤ winners ![(-1 : ℝ), -1] (-1) ∧ priceRevenue ![(-1 : ℝ), -1] (-1) = -2 := by
  have hw : (winners ![(-1 : ℝ), -1] (-1) : ℝ) = 2 := by
    rw [winners_neg1]
    norm_num
  refine ⟨by exact_mod_cast hw.ge, ?_⟩
  rw [priceRevenue, hw]
  norm_num

example : F2 ![(-1 : ℝ), -1] = 0 := by
  apply benchmark_eq_of le_rfl _ (Or.inl rfl)
  intro i _
  fin_cases i <;>
    (change priceRevenue ![(-1 : ℝ), -1] (-1) ≤ 0; rw [priceRevenue, winners_neg1]; norm_num)

example : optimalPriceRevenue ![(-1 : ℝ), -1] = 0 := by
  apply benchmark_eq_of le_rfl _ (Or.inl rfl)
  intro i _
  fin_cases i <;>
    (change priceRevenue ![(-1 : ℝ), -1] (-1) ≤ 0; rw [priceRevenue, winners_neg1]; norm_num)

/-! Boundary: fewer than two bidders give `F⁽²⁾ = 0`, while `F` can be positive. -/

example (b : Fin 1 → ℝ) : F2 b = 0 :=
  benchmark_eq_zero_of_card_lt b (by simp)

example (b : Fin 0 → ℝ) : optimalPriceRevenue b = 0 :=
  benchmark_eq_zero_of_card_lt b (by simp)

example : optimalPriceRevenue ![(7 : ℝ)] = 7 := by
  have hw : (winners ![(7 : ℝ)] 7 : ℝ) = 1 := by
    rw [winners_eq_sum]
    norm_num
  apply benchmark_eq_of (by norm_num)
  · intro i _
    fin_cases i
    change priceRevenue _ 7 ≤ 7
    rw [priceRevenue, hw]
    norm_num
  · right
    refine ⟨0, ?_, ?_⟩
    · change 1 ≤ winners _ 7
      exact_mod_cast hw.ge
    · change priceRevenue _ 7 = 7
      rw [priceRevenue, hw]
      norm_num

example (b : Fin 4 → ℝ) : F2 b ≤ optimalPriceRevenue b :=
  benchmark_antitone b (by norm_num)

/-! The transfer, normalization, and the failure of the converse. -/

-- A prior-free approximation of `F` transfers to every family of priors for posted prices.
example (β : ℝ) (R : (Fin 3 → ℝ) → ℝ) (h : IsPriorFreeApprox β optimalPriceRevenue R)
    (𝓕 : Set (FinitePrior (Fin 3 → ℝ))) : IsPriorIndependentApprox β R postedPrices 𝓕 :=
  h.isPriorIndependentApprox (benchmark_one_isNormalized 𝓕)

example : ¬ IsNormalized F2 (postedPrices (ι := Fin 2)) {FinitePrior.pure ![10, 0]} :=
  benchmark_two_not_isNormalized

example : IsPriorIndependentApprox 1 (fun b : Fin 2 → ℝ => priceRevenue b 1) postedPrices
    {FinitePrior.pure ![1, 1]} :=
  priceRevenue_one_isPriorIndependentApprox_point_mass

example : ¬ IsPriorFreeApprox 1000 F2 (fun b : Fin 2 → ℝ => priceRevenue b 1) :=
  not_isPriorFreeApprox_priceRevenue_one 1000

-- Transfer edge at `β = 0`: works without positivity of `β`, reducing to nonpositive expectations.
example (R : (Fin 2 → ℝ) → ℝ) (h : IsPriorFreeApprox 0 optimalPriceRevenue R)
    (𝓕 : Set (FinitePrior (Fin 2 → ℝ))) : IsPriorIndependentApprox 0 R postedPrices 𝓕 :=
  h.isPriorIndependentApprox (benchmark_one_isNormalized 𝓕)

-- `FinitePrior.weight` vanishes outside `support`.
example : (FinitePrior.pure (0 : Fin 2)).weight 1 = 0 :=
  (FinitePrior.pure (0 : Fin 2)).weight_eq_zero_of_notMem 1 (by simp [FinitePrior.pure])

end MathlibExtTest.GameTheory.MechanismDesign.DigitalGoodsBenchmark
