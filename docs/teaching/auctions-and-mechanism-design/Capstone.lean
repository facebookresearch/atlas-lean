/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.GameTheory.MechanismDesign.AuctionFormats
import MathlibExt.GameTheory.MechanismDesign.UniformTwoOptimalAuction
import Mathlib.Tactic.NormNum

/-! A client of the actual allocation, payment and order-statistics modules: no sampled values. -/

open MeasureTheory ProbabilityTheory
open MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

namespace AtlasTeaching.Auctions

private noncomputable def draws (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n ↦ volume.restrict (Set.Icc (0 : ℝ) 1)

/-- All three receipts, the last computed from the actual highest-other-bid price. -/
theorem uniformReceipts :
    (∫ b, vickreyPrice b ∂draws 2) = 1 / 3 ∧
    (∫ b, ∑ i, reservePayment (1 / 2) b i ∂draws 2) = 5 / 12 ∧
    (∫ b, vickreyPrice b ∂draws 3) = 1 / 2 := by
  refine ⟨integral_vickreyPrice_uniformTwo, uniformTwoReserveRevenue_half, ?_⟩
  let ν := volume.restrict (Set.Icc (0 : ℝ) 1)
  have : IsProbabilityMeasure ν :=
    ⟨by simp [ν, Real.volume_Icc]⟩
  apply integral_vickreyPrice_three_uniform (X := fun j (b : Fin 3 → ℝ) ↦ b j)
  · exact fun j ↦ measurable_pi_apply j
  · exact iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id (μ := ν)
  · exact fun j ↦ (measurePreserving_eval (fun _ : Fin 3 ↦ ν) j).map_eq

/-- The half-reserve value is an attained maximum over all admissible two-bidder mechanisms,
not just the best value over reserves. It is bounded by actual three-bidder Vickrey revenue. -/
theorem capstone :
    IsGreatest {R | ∃ p x, IsUniformTwoAdmissible p x ∧ R = ∫ b, ∑ i, x b i ∂draws 2}
        (∫ b, ∑ i, reservePayment (1 / 2) b i ∂draws 2) ∧
    (∫ b, ∑ i, reservePayment (1 / 2) b i ∂draws 2) ≤ ∫ b, vickreyPrice b ∂draws 3 := by
  obtain ⟨_, hr, h₃⟩ := uniformReceipts
  rw [hr, h₃]
  refine ⟨?_, by norm_num⟩
  simpa only [draws, eq_comm (a := (_ : ℝ))] using uniformTwo_optimalRevenue

end AtlasTeaching.Auctions
