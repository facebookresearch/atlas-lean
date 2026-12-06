/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.GameTheory.MechanismDesign.AuctionFormats
import MathlibExt.GameTheory.MechanismDesign.UniformTwoOptimalAuction
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The two-bidder reserve curve from virtual surplus

For independent uniform bidders the winner's virtual value is `2m − 1`, where `m` is the
maximum of the bids. If `m` falls below the reserve there is no sale. We apply the payment
identity to the actual reserve auction, then integrate against the law of `m`. This does not
use the reserve-revenue formula obtained by splitting the realized receipts into cases.
-/

namespace AtlasTeaching.Auctions.ReserveVirtual

open MeasureTheory ProbabilityTheory Set
open MathlibExt.GameTheory.MechanismDesign SingleParameter SingleItemPricing
open MathlibExt.Probability.Statistics.Measurement

private noncomputable abbrev ν : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
private noncomputable abbrev μ : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ ν
private instance : IsProbabilityMeasure ν := ⟨by simp [ν, Real.volume_Icc]⟩
private noncomputable def gain (r m : ℝ) : ℝ := if r ≤ m then 2 * m - 1 else 0

private theorem winner_gain (r : ℝ) (b : Fin 2 → ℝ) :
    ∑ i, (2 * b i - 1) * reserveAllocation r b i = gain r (max (b 0) (b 1)) := by
  rw [Fin.sum_univ_two, reserveAllocation_finTwo_zero, reserveAllocation_finTwo_one]
  by_cases h : b 1 ≤ b 0
  · rw [max_eq_left h]
    simp only [h, not_lt.mpr h, and_true, and_false, ite_false, mul_zero, add_zero, gain]
    split <;> simp_all
  · have h' := not_le.mp h
    rw [max_eq_right h'.le]
    simp only [h, h', and_true, and_false, ite_false, mul_zero, zero_add, gain]
    split <;> simp_all

private theorem lowest {r : ℝ} (hr : 0 ≤ r) (i : Fin 2) :
    truthfulUtility (interimAlloc μ (reserveAllocation r) i)
      (interimPayment μ (reservePayment r) i) 0 = 0 := by
  have hz (b : Fin 2 → ℝ) : reservePayment r (Function.update b i 0) i = 0 := by
    fin_cases i
    · rw [show (⟨0, by decide⟩ : Fin 2) = 0 by rfl, reservePayment_finTwo_zero]
      simp only [Function.update_self, Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide)]
      split_ifs with h
      · rw [le_antisymm h.1 hr, max_eq_left h.2]
      · rfl
    · rw [show (⟨1, by decide⟩ : Fin 2) = 1 by rfl, reservePayment_finTwo_one]
      simp only [Function.update_self, Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide)]
      split_ifs with h
      · rw [le_antisymm h.1 hr, max_eq_left h.2.le]
      · rfl
  simp [truthfulUtility, interimPayment, hz]

private lemma maxLaw : HasLaw (fun b : Fin 2 → ℝ ↦ max (b 0) (b 1)) (betaMeasure 2 1) μ := by
  have hi := iIndepFun_pi (ι := Fin 2) (X := fun _ ↦ id) (μ := fun _ ↦ ν)
    (fun _ ↦ aemeasurable_id)
  have hl (j : Fin 2) := (measurePreserving_eval (fun _ : Fin 2 ↦ ν) j).map_eq
  have order (b : Fin 2 → ℝ) : orderStatistic b (1 : Fin 2) = max (b 0) (b 1) :=
    (apply_vickreyWinner_eq_orderStatistic b).symm.trans (vickreyWinner_bid_finTwo b)
  have h := hasLaw_orderStatistic_betaMeasure (X := fun j (b : Fin 2 → ℝ) ↦ b j)
    (fun j ↦ measurable_pi_apply j) hi hl (1 : Fin 2)
  have hm : (fun b : Fin 2 → ℝ ↦ orderStatistic b (1 : Fin 2)) =
      fun b ↦ max (b 0) (b 1) := funext order
  change HasLaw (fun b : Fin 2 → ℝ ↦ orderStatistic b (1 : Fin 2))
    (betaMeasure (((1 : Fin 2) : ℕ) + 1) ((2 : ℝ) - ((1 : Fin 2) : ℕ))) μ at h
  rw [hm] at h
  convert h using 1
  norm_num

private lemma integral_gain {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (∫ x, gain r x ∂betaMeasure 2 1) = (1 + 3*r^2 - 4*r^3)/3 := by
  have density : betaMeasure 2 1 = (volume.restrict (Ioc (0 : ℝ) 1)).withDensity
      (fun x ↦ ENNReal.ofReal (2*x)) := by
    have h := betaMeasure_nat_eq_withDensity 1 0
    norm_num only [Nat.cast_one, Nat.cast_zero, Nat.choose, Nat.reduceAdd, Nat.cast_ofNat,
      zero_add, add_zero, one_add_one_eq_two, pow_one, pow_zero, mul_one] at h
    exact h
  rw [density, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hg : (fun x : ℝ ↦ (ENNReal.ofReal (2*x)).toReal • gain r x)
      =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] (Ioi r).indicator (fun x : ℝ ↦ 2*x*(2*x-1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, (volume.restrict (Ioc (0 : ℝ) 1)).ae_ne r]
      with x hx hxr
    rw [ENNReal.toReal_ofReal (by linarith [hx.1] : 0 ≤ 2*x), smul_eq_mul]
    by_cases h : r < x
    · simp [gain, h.le, Set.indicator, h]
    · have h' : x < r := lt_of_le_of_ne (not_lt.mp h) hxr
      simp [gain, not_le.mpr h', Set.indicator, h]
  rw [integral_congr_ae hg, integral_indicator measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi, inter_comm, Ioc_inter_Ioi, max_eq_right hr0,
    ← intervalIntegral.integral_of_le hr1]
  have primitive (x : ℝ) : HasDerivAt (fun t : ℝ ↦ 4 / 3 * t^3 - t^2) (2*x*(2*x-1)) x := by
    convert ((((hasDerivAt_id x).pow 3).const_mul (4/3)).sub ((hasDerivAt_id x).pow 2)) using 1
    · funext t; simp
    · simp; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ primitive x)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  ring

/-- The virtual-surplus calculation independently recovers the actual reserve revenue. -/
theorem two_bidder_curve {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (∫ b, reserveReceipt r b ∂μ) = (1 + 3 * r ^ 2 - 4 * r ^ 3) / 3 := by
  obtain ⟨hm, _, _, hx, hxs, hIC, _⟩ := isUniformTwoAdmissible_reserve r
  have law := valueLaw_unitUniform (ι := Fin 2)
  have h := integral_sum_payment_eq (fun (_ : Fin 2) (_ : ℝ) ↦ (1 : ℝ))
    (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ zero_lt_one) (fun _ ↦ continuousOn_const)
    (fun _ _ _ ↦ zero_lt_one) (fun _ ↦ by simp) hm (reserveAllocation_finTwo_mem r)
    (by rw [law]; exact hx) (by rw [law]; exact hxs) (by rw [law]; exact hIC)
  rw [law] at h
  simp only [virtualValue_unitUniform, lowest hr0, Finset.sum_const_zero, sub_zero] at h
  change (∫ b, ∑ i, reservePayment r b i ∂μ) = _
  rw [h]
  simp_rw [winner_gain]
  have hg : Measurable (gain r) :=
    Measurable.ite measurableSet_Ici (by fun_prop) measurable_const
  exact (maxLaw.integral_comp hg.aestronglyMeasurable).trans (integral_gain hr0 hr1)

end AtlasTeaching.Auctions.ReserveVirtual
