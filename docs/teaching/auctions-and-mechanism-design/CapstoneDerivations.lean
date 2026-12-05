/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.GameTheory.MechanismDesign.AuctionFormats
import MathlibExt.GameTheory.MechanismDesign.UniformTwoReserve
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # A second calculation of the three-bidder price

Instead of using the mean of a beta law, count how many of the three draws lie below a
cutoff. The survival function on the unit interval is `1 − 3s² + 2s³`. Integrating it gives
the expected receipt. The last exercise evaluates the two actual auction rules on one profile.
-/

namespace AtlasTeaching.Auctions.CapstoneDerivations

open Set MeasureTheory ProbabilityTheory
open MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

private noncomputable abbrev ν : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
private noncomputable abbrev μ : Measure (Fin 3 → ℝ) := Measure.pi fun _ : Fin 3 ↦ ν
private instance : IsProbabilityMeasure ν := ⟨by simp [ν, Real.volume_Icc]⟩

private theorem le_event (s : ℝ) : MeasurableSet {b : Fin 3 → ℝ | vickreyPrice b ≤ s} := by
  have he : {b : Fin 3 → ℝ | vickreyPrice b ≤ s} =
      ⋃ i : Fin 3, {b | vickreyWinner b = i} ∩ ⋂ j ∈ Finset.univ.erase i, {b | b j ≤ s} := by
    ext b
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_iInter, Finset.mem_erase,
      Finset.mem_univ, and_true, vickreyPrice_le_iff (by decide : 2 ≤ 3)]
    constructor
    · intro h
      exact ⟨_, rfl, h⟩
    · rintro ⟨i, rfl, h⟩
      exact h
  rw [he]
  exact MeasurableSet.iUnion fun i ↦ (measurableSet_vickreyWinner_eq i).inter
    (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_le (measurable_pi_apply j) measurable_const)

private theorem price_bounds : ∀ᵐ b ∂μ, vickreyPrice b ∈ Icc (0 : ℝ) 1 := by
  have h : ∀ᵐ b ∂μ, ∀ i, b i ∈ Icc (0 : ℝ) 1 := by
    rw [ae_all_iff]
    exact fun i ↦ Measure.tendsto_eval_ae_ae.eventually (ae_restrict_mem measurableSet_Icc)
  filter_upwards [h] with b hb
  exact ⟨vickreyPrice_nonneg (fun j ↦ (hb j).1),
    (vickreyPrice_le_iff (by decide : 2 ≤ 3) b 1).2 (fun j _ ↦ (hb j).2)⟩

private theorem cdf {s : ℝ} (hs : s ∈ Icc 0 1) :
    μ.real {b | vickreyPrice b ≤ s} = 3 * s ^ 2 - 2 * s ^ 3 := by
  have hi := iIndepFun_pi (ι := Fin 3) (X := fun _ ↦ id) (μ := fun _ ↦ ν)
    (fun _ ↦ aemeasurable_id)
  have hl (j : Fin 3) := (measurePreserving_eval (fun _ : Fin 3 ↦ ν) j).map_eq
  rw [measureReal_vickreyPrice_le_uniform (X := fun j (b : Fin 3 → ℝ) ↦ b j) (by decide)
    (fun j ↦ measurable_pi_apply j) hi hl hs]
  simp only [binomTail, show Finset.Icc (3 - 1) 3 = ({2, 3} : Finset ℕ) by decide]
  norm_num [Nat.choose]
  ring

/-- Compute the expectation from the survival integral, without a beta-mean theorem. -/
theorem mean_from_survival : (∫ b, vickreyPrice b ∂μ) = 1 / 2 := by
  have hint : Integrable (fun b : Fin 3 → ℝ ↦ vickreyPrice b) μ := by
    refine Integrable.of_bound (measurable_of_Iic le_event).aestronglyMeasurable 1 ?_
    filter_upwards [price_bounds] with b hb
    simpa [Real.norm_eq_abs, abs_of_nonneg hb.1] using hb.2
  rw [hint.integral_eq_integral_meas_lt (price_bounds.mono fun _ h ↦ h.1)]
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (Ioc_subset_Ioi_self : Ioc (0 : ℝ) 1 ⊆ Ioi 0) ?_]
  · have hs : EqOn (fun s ↦ μ.real {b | s < vickreyPrice b})
        (fun s ↦ 1 - 3 * s ^ 2 + 2 * s ^ 3) (Ioc (0 : ℝ) 1) := by
      intro s h
      change μ.real {b | s < vickreyPrice b} = _
      rw [show {b : Fin 3 → ℝ | s < vickreyPrice b} = {b | vickreyPrice b ≤ s}ᶜ by
        ext; simp, measureReal_compl (le_event s), probReal_univ, cdf ⟨h.1.le, h.2⟩]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioc hs, ← intervalIntegral.integral_of_le zero_le_one]
    have deriv (x : ℝ) : HasDerivAt (fun t : ℝ ↦ t - t ^ 3 + t ^ 4 / 2)
        (1 - 3 * x ^ 2 + 2 * x ^ 3) x := by
      convert (((hasDerivAt_id x).sub ((hasDerivAt_id x).pow 3)).add
        (((hasDerivAt_id x).pow 4).div_const 2)) using 1
      · funext t
        simp
      · simp
        ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ deriv x)
      (by apply Continuous.intervalIntegrable; fun_prop)]
    norm_num
  · rintro s ⟨hs, hn⟩
    have h1 : 1 < s := lt_of_not_ge fun h ↦ hn ⟨hs, h⟩
    apply (measureReal_eq_zero_iff (by finiteness)).2
    simpa only [ae_iff, not_le] using
      (price_bounds.mono fun b hb ↦ (hb.2.trans h1.le) : ∀ᵐ b ∂μ, vickreyPrice b ≤ s)

-- A profile where the two-bidder reserve auction collects more. The third bidder raises
-- competition in expectation; it does not substitute for an actual reserve at every profile.
example : reserveReceipt (1/2) (![4/5, 1/10] : Fin 2 → ℝ) = 1/2 ∧
    vickreyPrice (![4/5, 1/10, 1/5] : Fin 3 → ℝ) = 1/5 := by
  constructor
  · norm_num [reserveReceipt_finTwo]
  · let b : Fin 3 → ℝ := ![4/5, 1/10, 1/5]
    change vickreyPrice b = 1/5
    have first : vickreyWinner b = 0 := by
      apply vickreyWinner_eq_of_forall_lt
      intro j hj
      fin_cases j <;> norm_num [b] at *
    apply le_antisymm
    · apply (vickreyPrice_le_iff (by decide : 2 ≤ 3) b _).2
      rw [first]
      intro j hj
      fin_cases j <;> norm_num [b] at *
    · have h := (vickreyPrice_le_iff (by decide : 2 ≤ 3) b _).1 le_rfl 2
      exact h (by rw [first]; decide)

end AtlasTeaching.Auctions.CapstoneDerivations
