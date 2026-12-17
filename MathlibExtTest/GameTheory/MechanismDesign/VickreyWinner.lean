/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.VickreyWinner

/-! # Tests for the Vickrey winner and price as order statistics

Concrete profiles for `MathlibExt.GameTheory.MechanismDesign.VickreyWinner`: a strict maximum, a
tie among the highest bids, a tie between the price and the winning bid, the price and the
winning bid read off as order statistics, and measurability of a winning event.
-/

open MathlibExt.Probability.Statistics.Measurement MathlibExt.GameTheory.MechanismDesign

namespace VickreyWinnerTest

/-- A strict maximum wins: at `(3, 1, 2)` bidder `0` wins. -/
theorem winner_312 : vickreyWinner (![3, 1, 2] : Fin 3 → ℝ) = 0 := by
  apply vickreyWinner_eq_of_forall_lt
  intro j hj
  fin_cases j
  · exact absurd rfl hj
  · norm_num
  · norm_num

/-- At `(3, 1, 2)` the price is the highest other bid, `2`. -/
theorem price_312 : vickreyPrice (![3, 1, 2] : Fin 3 → ℝ) = 2 := by
  apply le_antisymm
  · rw [vickreyPrice_le_iff (by norm_num), winner_312]
    intro j hj
    fin_cases j
    · exact absurd rfl hj
    · norm_num
    · norm_num
  · have h := (vickreyPrice_le_iff (by norm_num) (![3, 1, 2] : Fin 3 → ℝ) _).1 le_rfl 2
      (by rw [winner_312]; decide)
    simpa using h

/-- The price is the second-highest bid: the order statistic of index `1` of `(3, 1, 2)` is
`2`. -/
example : orderStatistic (![3, 1, 2] : Fin 3 → ℝ) ⟨1, by norm_num⟩ = 2 := by
  have h := vickreyPrice_eq_orderStatistic (by norm_num) (![3, 1, 2] : Fin 3 → ℝ)
  rw [price_312] at h
  exact h.symm

/-- The winning bid is the highest bid: the order statistic of index `2` of `(3, 1, 2)` is
`3`. -/
example : orderStatistic (![3, 1, 2] : Fin 3 → ℝ) ⟨2, by norm_num⟩ = 3 := by
  have h := apply_vickreyWinner_eq_orderStatistic (![3, 1, 2] : Fin 3 → ℝ)
  rw [winner_312] at h
  simpa using h.symm

/-- A tie among the highest bids: at `(2, 2, 1)` the least-index rule gives the item to bidder
`0`, who pays the tied bid `2`. -/
example : vickreyWinner (![2, 2, 1] : Fin 3 → ℝ) = 0 ∧
    vickreyPrice (![2, 2, 1] : Fin 3 → ℝ) = 2 := by
  have hw : vickreyWinner (![2, 2, 1] : Fin 3 → ℝ) = 0 :=
    (vickreyWinner_eq_iff _ _).2
      ⟨fun j => by fin_cases j <;> norm_num, fun j hj => absurd hj (Fin.not_lt_zero j)⟩
  refine ⟨hw, le_antisymm ?_ ?_⟩
  · rw [vickreyPrice_le_iff (by norm_num), hw]
    intro j _
    fin_cases j <;> norm_num
  · have h := (vickreyPrice_le_iff (by norm_num) (![2, 2, 1] : Fin 3 → ℝ) _).1 le_rfl 1
      (by rw [hw]; decide)
    simpa using h

/-- Bidder `1` does not win the tie at `(2, 2, 1)`: a lower index bids as much. -/
example : vickreyWinner (![2, 2, 1] : Fin 3 → ℝ) ≠ 1 := by
  rw [Ne, vickreyWinner_eq_iff]
  rintro ⟨-, h⟩
  have := h 0 (by decide)
  norm_num at this

/-- The profiles at which bidder `1` of three wins form a measurable set. -/
example : MeasurableSet {b : Fin 3 → ℝ | vickreyWinner b = 1} :=
  measurableSet_vickreyWinner_eq 1

end VickreyWinnerTest
