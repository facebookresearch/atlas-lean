/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.GameTheory.MechanismDesign.AuctionFormats
import MathlibExt.GameTheory.MechanismDesign.BulowKlemperer
import MathlibExt.GameTheory.MechanismDesign.UniformTwoOptimalRevenue
import Mathlib.Tactic.NormNum

/-! # Three bidders: a virtual-surplus calculation

Always selling gives the object to the largest of the three uniform values, even if all
virtual values are negative. The winner has mean value `3/4`; the expected payment is its
mean virtual value `2 · (3/4) − 1`, not its positive part.
-/

namespace AtlasTeaching.Auctions.ThirdBidderVirtual

open Set MeasureTheory ProbabilityTheory
open MathlibExt.GameTheory.MechanismDesign
open MathlibExt.Probability.Statistics.Measurement

private noncomputable abbrev ν : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
private noncomputable abbrev μ : Measure (Fin 3 → ℝ) := Measure.pi (fun _ : Fin 3 ↦ ν)
private instance : IsProbabilityMeasure ν := ⟨by simp [ν, Real.volume_Icc]⟩
private noncomputable def maximum (b : Fin 3 → ℝ) := b (vickreyWinner b)

private lemma largest_law : HasLaw maximum (betaMeasure 3 1) μ := by
  have hi := iIndepFun_pi (ι := Fin 3) (X := fun _ ↦ id) (μ := fun _ ↦ ν)
    (fun _ ↦ aemeasurable_id)
  have hl (i : Fin 3) := (measurePreserving_eval (fun _ : Fin 3 ↦ ν) i).map_eq
  have h := hasLaw_orderStatistic_betaMeasure (X := fun j (b : Fin 3 → ℝ) ↦ b j)
    (fun i ↦ measurable_pi_apply i) hi hl (2 : Fin 3)
  change HasLaw (fun b : Fin 3 → ℝ ↦ orderStatistic b (2 : Fin 3))
    (betaMeasure (((2 : Fin 3) : ℕ) + 1) ((3 : ℝ) - ((2 : Fin 3) : ℕ))) μ at h
  have e : (fun b : Fin 3 → ℝ ↦ orderStatistic b (2 : Fin 3)) = maximum :=
    funext fun b ↦ (apply_vickreyWinner_eq_orderStatistic b).symm
  rw [e] at h
  convert h using 1
  norm_num

private lemma largest_integrable : Integrable maximum μ := by
  apply Integrable.of_bound largest_law.aemeasurable.aestronglyMeasurable 1
  have h : ∀ᵐ b ∂μ, ∀ i, b i ∈ Icc (0 : ℝ) 1 := by
    rw [ae_all_iff]
    exact fun i ↦ Measure.tendsto_eval_ae_ae.eventually (ae_restrict_mem measurableSet_Icc)
  filter_upwards [h] with b hb
  exact (Real.norm_of_nonneg (hb (vickreyWinner b)).1).le.trans (hb (vickreyWinner b)).2

/-- Use the virtual value of the highest bid, not the beta mean or the survival integral of
*the second price*. The resulting integral is the actual Vickrey price under the product law. -/
theorem revenue_from_highest_virtual : (∫ b, vickreyPrice b ∂μ) = 1 / 2 := by
  have hn : (∫ _ : ℝ in (0 : ℝ)..1, (1 : ℝ)) = 1 := by simp
  have hν : BulowKlemperer.commonLaw (fun _ ↦ 1) 1 = ν :=
    congrFun (SingleItemPricing.valueLaw_unitUniform (ι := Unit)) ()
  have hμ : BulowKlemperer.profileLaw 3 (fun _ ↦ 1) 1 = μ := by
    simp only [BulowKlemperer.profileLaw, hν, μ]
  have identity := BulowKlemperer.integral_vickreyPrice_eq (m := 3) zero_lt_one
    continuousOn_const (fun _ _ ↦ zero_lt_one) hn
  rw [hμ] at identity
  simp only [SingleItemPricing.virtualValue_unitUniform] at identity
  change (∫ b, vickreyPrice b ∂μ) = ∫ b, 2 * maximum b - 1 ∂μ at identity
  have hm : (∫ b, maximum b ∂μ) = 3 / 4 := by
    rw [largest_law.integral_eq, integral_id_betaMeasure (by norm_num) (by norm_num)]
    norm_num
  rw [identity, integral_sub (largest_integrable.const_mul 2) (integrable_const 1),
    integral_const_mul, hm]
  norm_num

end AtlasTeaching.Auctions.ThirdBidderVirtual
