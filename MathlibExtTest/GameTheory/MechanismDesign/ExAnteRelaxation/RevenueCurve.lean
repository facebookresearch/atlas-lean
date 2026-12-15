/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation.RevenueCurve
import Mathlib.Tactic.NormNum

/-! # Revenue-curve inequalities for a posted offer -/

open MeasureTheory Set
open MathlibExt.GameTheory.MechanismDesign.SingleParameter
open MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation

/-! ### The single-bidder bound on a nontrivial mechanism -/

-- A posted price `r ∈ [0, 1]` to one uniform bidder satisfies every hypothesis, and the bound
-- reads `r (1 - r) ≤ R (1 - r) = (1 - r) r`, with equality.
example {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    ∫ t in (0 : ℝ)..1, postedPricePayment r t * 1 ≤
      uniformRevenueCurve (∫ t in (0 : ℝ)..1, postedPriceAlloc r t * 1) := by
  refine integral_payment_mul_density_le_revenueCurve zero_lt_one continuousOn_const
    (fun _ _ => zero_lt_one) (by simp) (isIncentiveCompatibleOn_postedPrice r 0 1)
    (fun t _ => by unfold postedPriceAlloc; split_ifs <;> norm_num)
    ?_ uniform_isDensityRevenueCurve concaveOn_uniformRevenueCurve
  unfold truthfulUtility postedPriceAlloc postedPricePayment
  split_ifs with h
  · exact absurd h (not_lt.2 hr.1)
  · simp

example {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    ∫ t in (0 : ℝ)..1, postedPricePayment r t * 1 = r * (1 - r) := by
  rw [integral_postedPricePayment_mul_density hr continuousOn_const (by simp)]
  simp

/-! ### Negative checks -/

-- Interim individual rationality cannot be dropped: an entry fee `1` with no sale is
-- incentive compatible (all reports are alike) and earns `1 > R 0 = 0`.
example : IsIncentiveCompatibleOn (fun _ => 0) (fun _ => 1) 0 1 ∧
    uniformRevenueCurve (∫ _t in (0 : ℝ)..1, (0 : ℝ) * 1) < ∫ _t in (0 : ℝ)..1, (1 : ℝ) * 1 ∧
    truthfulUtility (fun _ => 0) (fun _ => 1) 0 < 0 := by
  refine ⟨fun s _ t _ => le_rfl, ?_, ?_⟩
  · simp [uniformRevenueCurve]
  · simp [truthfulUtility]
