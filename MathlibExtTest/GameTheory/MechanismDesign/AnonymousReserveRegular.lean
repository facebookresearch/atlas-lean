/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.AnonymousReserveRegular
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Checks for the regular-class sharpness of `π²/6` -/

open MeasureTheory Filter Real
open scoped ENNReal
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

example : sSup regularRatios = ENNReal.ofReal (π ^ 2 / 6) := sSup_regularRatios

/-- A concrete grid on `[2, 10]`. -/
private noncomputable def grid210 : ReserveGrid := ⟨2, 10, by norm_num, by norm_num⟩

example : (∀ n, anonymousPricingBenchmark (grid210.lawFin n) ≤ 1) ∧
    ENNReal.ofReal (π ^ 2 / 6 - (grid210.a - 1) - 1 / grid210.b) ≤
      liminf (fun n => anonymousReserveBenchmark (grid210.lawFin n)) atTop :=
  ⟨fun n => grid210.anonymousPricingBenchmark_lawFin_le_one n,
    grid210.le_liminf_anonymousReserveBenchmark⟩

-- Every bidder of the grid is regular.
example (n : ℕ) (i : Fin (ReserveGrid.gridIndexBound n + 1)) : IsRegular (grid210.lawFin n i) :=
  grid210.lawFin_isRegular n i

-- The i.i.d. witness is irregular, so the regular lower bound needs its own construction.
example : ¬ IsRegular (witnessLaw 1) := not_isRegular_witnessLaw_one

/-! ### Numbers for the grid on `[2, 10]` -/

-- With one cell (`n = 0`) the grid has mesh `8`, points `2` and `10`, and two bidders.
example : grid210.δ 0 = 8 ∧ grid210.pt 0 0 = 2 ∧ grid210.pt 0 1 = 10 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [ReserveGrid.δ, ReserveGrid.pt, grid210]

example : ReserveGrid.gridIndexBound 0 + 1 = 2 := rfl

-- `V(2) = 2 log 2`, and the top bidder's budget `ρ₁` is `V(10)`.
example : vBudget 2 = 2 * Real.log 2 := by
  unfold vBudget
  rw [show (1 : ℝ) - 2⁻¹ = 2⁻¹ by norm_num, Real.log_inv]
  ring

example : grid210.ρ 0 1 = vBudget 10 := by
  simp [ReserveGrid.ρ, ReserveGrid.Vg, ReserveGrid.pt, ReserveGrid.δ, grid210]

example : 0 < anonymousPricingBenchmark (grid210.lawFin 0) :=
  grid210.anonymousPricingBenchmark_lawFin_pos 0

-- Fix the endpoints and refine the mesh. The lower bound on the liminf is at least `0.54`.
example : ENNReal.ofReal (54 / 100) ≤
    liminf (fun n => anonymousReserveBenchmark (grid210.lawFin n)) atTop := by
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) grid210.le_liminf_anonymousReserveBenchmark
  have h : grid210.a = 2 ∧ grid210.b = 10 := ⟨rfl, rfl⟩
  rw [h.1, h.2]
  nlinarith [Real.pi_gt_d2]

-- The explicit lower bound for these endpoints is below `0.6`. This is not an upper bound
-- on the liminf or on the revenue of any market.
example : π ^ 2 / 6 - (grid210.a - 1) - 1 / grid210.b < 6 / 10 := by
  have h : grid210.a = 2 ∧ grid210.b = 10 := ⟨rfl, rfl⟩
  rw [h.1, h.2]
  nlinarith [Real.pi_lt_d2, Real.pi_pos]

-- Two i.i.d. witness bidders do not form a regular market.
example : ¬ ∀ i : Fin 2, IsRegular ((fun _ : Fin 2 => witnessLaw 1) i) :=
  fun h => not_isRegular_witnessLaw_one (h 0)
