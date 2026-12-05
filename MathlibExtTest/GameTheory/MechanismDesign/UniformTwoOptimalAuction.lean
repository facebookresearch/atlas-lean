/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.UniformTwoOptimalAuction
import Mathlib.Tactic.NormNum

/-! # Clients of the two-uniform optimal auction

Concrete profiles exercise the tie rules of the per-bidder forms: a bid equal to the reserve buys,
and equal top bids go to bidder `0`. The second-price auction without a reserve is admissible but
raises `1 / 3 < 5 / 12`, so admissibility alone does not give optimality.
-/

namespace MathlibExtTest.GameTheory.MechanismDesign.UniformTwoOptimalAuction

open Set MeasureTheory
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

local notation "μ₂" => Measure.pi fun _ : Fin 2 => volume.restrict (Icc (0 : ℝ) 1)

-- The higher bid wins at the larger of the reserve and the other bid.
example : reservePayment (1 / 2) (![7 / 10, 3 / 10] : Fin 2 → ℝ) 0 = 1 / 2 := by
  rw [reservePayment_finTwo_zero]
  norm_num

example : reservePayment (1 / 2) (![3 / 10, 7 / 10] : Fin 2 → ℝ) 1 = 1 / 2 := by
  rw [reservePayment_finTwo_one]
  norm_num

example : reservePayment (1 / 2) (![3 / 5, 4 / 5] : Fin 2 → ℝ) 1 = 3 / 5 := by
  rw [reservePayment_finTwo_one]
  norm_num

-- A bid equal to the reserve buys, at the reserve.
example : reserveAllocation (1 / 2) (![1 / 2, 0] : Fin 2 → ℝ) 0 = 1 ∧
    reservePayment (1 / 2) (![1 / 2, 0] : Fin 2 → ℝ) 0 = 1 / 2 := by
  rw [reserveAllocation_finTwo_zero, reservePayment_finTwo_zero]
  norm_num

-- Equal top bids go to bidder `0`; bidder `1` gets nothing and pays nothing.
example : reserveAllocation (1 / 2) (![4 / 5, 4 / 5] : Fin 2 → ℝ) 0 = 1 ∧
    reserveAllocation (1 / 2) (![4 / 5, 4 / 5] : Fin 2 → ℝ) 1 = 0 ∧
    reservePayment (1 / 2) (![4 / 5, 4 / 5] : Fin 2 → ℝ) 0 = 4 / 5 := by
  rw [reserveAllocation_finTwo_zero, reserveAllocation_finTwo_one, reservePayment_finTwo_zero]
  norm_num

-- Both bids below the reserve: the item is not sold.
example : reserveAllocation (1 / 2) (![2 / 5, 3 / 10] : Fin 2 → ℝ) 0 = 0 ∧
    reserveAllocation (1 / 2) (![2 / 5, 3 / 10] : Fin 2 → ℝ) 1 = 0 := by
  rw [reserveAllocation_finTwo_zero, reserveAllocation_finTwo_one]
  norm_num

-- The second-price auction without a reserve is admissible but not optimal.
example : IsUniformTwoAdmissible (reserveAllocation 0) (reservePayment 0) ∧
    ∫ t, ∑ i, reservePayment 0 t i ∂μ₂ < 5 / 12 := by
  refine ⟨isUniformTwoAdmissible_reserve 0, ?_⟩
  rw [show (∫ t, ∑ i, reservePayment 0 t i ∂μ₂) = 1 / 3 from uniformTwoReserveRevenue_zero]
  norm_num

-- Every admissible mechanism is dominated by the reserve-`1 / 2` auction, here the one without a
-- reserve.
example : ∫ t, ∑ i, reservePayment 0 t i ∂μ₂ ≤ ∫ t, ∑ i, reservePayment (1 / 2) t i ∂μ₂ :=
  integral_sum_le_reserveHalf (isUniformTwoAdmissible_reserve 0)

-- The maximal revenue is attained, not merely approached.
example : (5 / 12 : ℝ) ∈ {R | ∃ p x, IsUniformTwoAdmissible p x ∧ ∫ t, ∑ i, x t i ∂μ₂ = R} :=
  uniformTwo_optimalRevenue.1

end MathlibExtTest.GameTheory.MechanismDesign.UniformTwoOptimalAuction
