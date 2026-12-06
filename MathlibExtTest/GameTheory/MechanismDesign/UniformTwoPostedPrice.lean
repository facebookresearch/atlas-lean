/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.UniformTwoPostedPrice
import Mathlib.Tactic.NormNum

/-! # Expected revenues of common posted prices for two independent `U[0,1]` bidders -/

open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
open MeasureTheory Set

private noncomputable abbrev bidders : Measure (Fin 2 → ℝ) :=
  Measure.pi (fun _ : Fin 2 => volume.restrict (Icc (0 : ℝ) 1))

-- One offer of one half: three of the four equal-area quadrants yield a sale.
example : (∫ v, anonymousReceipt (1 / 2) v ∂bidders) = 3 / 8 := by
  rw [uniformTwo_anonymousRevenue (by constructor <;> norm_num)]
  norm_num

example : (∫ v, anonymousReceipt 1 v ∂bidders) = 0 := by
  rw [uniformTwo_anonymousRevenue (by constructor <;> norm_num)]
  norm_num

example : (∫ v, anonymousReceipt 0 v ∂bidders) = 0 := by
  rw [uniformTwo_anonymousRevenue (by constructor <;> norm_num)]
  norm_num

example : (∫ v, anonymousReceipt 2 v ∂bidders) = 0 :=
  uniformTwo_anonymousRevenue_of_one_lt (by norm_num)

example : (∫ v, anonymousReceipt (1 / √3) v ∂bidders) = 2 / (3 * √3) :=
  uniformTwo_anonymousRevenue_at_optimal_price

-- For two independent `U[0,1]` bidders, the price one half earns less than the greatest expected
-- revenue `2 / (3 * √3)`.
example : (∫ v, anonymousReceipt (1 / 2) v ∂bidders) < 2 / (3 * √3) := by
  rw [uniformTwo_anonymousRevenue (by constructor <;> norm_num)]
  have hs := Real.sqrt_pos.2 (show (0 : ℝ) < 3 by norm_num)
  apply (lt_div_iff₀ (mul_pos (by norm_num) hs)).2
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), sq_nonneg (√3 - 16 / 9)]
