/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Probability.CDF

@[expose] public section

/-! # Revenue at an anonymous posted price

A seller offers one item at the same price to every bidder. The seller collects that price
once if any bidder accepts, regardless of who receives the item. Acceptance at equality
matters: the probability of no sale involves the *strict* lower tail of each value,
even if the marginal law has a point mass at the price.

Source for the mechanism: Alaei, Hartline, Niazadeh, Pountourakis and Yuan, “Optimal auctions
vs. anonymous pricing”, *Games and Economic Behavior* 118 (2019), §2. Here the sale event and
its expected receipt are derived for arbitrary real marginal probability laws.
-/

open Set MeasureTheory

namespace MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

/-- Seller's receipt on a value profile at a common price, when ties accept the offer. -/
noncomputable def anonymousReceipt {ι : Type*} (p : ℝ) (v : ι → ℝ) : ℝ := by
  classical
  exact if ∃ i, p ≤ v i then p else 0

/-- Probability of making a sale at a common price. The factor for each marginal
is the probability of a strict refusal, rather than the usual right-continuous CDF. -/
theorem anonymousSaleProbability_eq {ι : Type*} [Fintype ι] (μ : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (p : ℝ) :
    (Measure.pi μ).real {v | ∃ i, p ≤ v i} = 1 - ∏ i, (μ i).real (Iio p) := by
  classical
  let N := univ.pi (fun _ : ι => Iio p)
  have hm : MeasurableSet N :=
    MeasurableSet.pi (Set.to_countable _) (fun _ _ => measurableSet_Iio)
  have hsale : {v : ι → ℝ | ∃ i, p ≤ v i} = Nᶜ := by
    ext v
    simp [N, Set.mem_pi]
  rw [hsale, measureReal_compl hm]
  simp [N, measureReal_def, ENNReal.toReal_prod]

/-- At a fixed common price, expected revenue under independent marginal probability
laws uses the probability that every value is strictly below the price. No density,
regularity, identical-distribution, or non-atomicity assumption is needed. -/
theorem expectedAnonymousRevenue_eq {ι : Type*} [Fintype ι] (μ : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (p : ℝ) :
    ∫ v, anonymousReceipt p v ∂Measure.pi μ = p * (1 - ∏ i, (μ i).real (Iio p)) := by
  classical
  let S := {v : ι → ℝ | ∃ i, p ≤ v i}
  have hm : MeasurableSet S := by
    have he : S = ⋃ i : ι, {v : ι → ℝ | p ≤ v i} := by ext; simp [S]
    rw [he]
    exact MeasurableSet.iUnion (fun i => measurableSet_le measurable_const (measurable_pi_apply i))
  have hrec : anonymousReceipt (ι := ι) p = S.indicator (fun _ => p) := by
    funext v
    by_cases h : ∃ i, p ≤ v i <;> simp [anonymousReceipt, indicator, S, h]
  rw [hrec, integral_indicator_const p hm, smul_eq_mul, mul_comm, ← anonymousSaleProbability_eq]

/-- The conventional right-continuous CDF can be used if no marginal has an atom
at this particular price. Atoms elsewhere are allowed. -/
theorem expectedAnonymousRevenue_eq_cdf {ι : Type*} [Fintype ι] (μ : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (p : ℝ) (hp : ∀ i, μ i {p} = 0) :
    ∫ v, anonymousReceipt p v ∂Measure.pi μ = p * (1 - ∏ i, ProbabilityTheory.cdf (μ i) p) := by
  rw [expectedAnonymousRevenue_eq]
  have he (i : ι) : (μ i).real (Iio p) = ProbabilityTheory.cdf (μ i) p := by
    rw [ProbabilityTheory.cdf_eq_real]
    exact measureReal_congr (Iio_ae_eq_Iic' (hp i))
  simp only [he]

/-- In a coupling that raises every value, the seller's common-price receipt can only
increase at a nonnegative price. No distributional assumptions are required. -/
theorem anonymousReceipt_mono {ι : Type*} {p : ℝ} (hp : 0 ≤ p) :
    Monotone (anonymousReceipt (ι := ι) p) := by
  classical
  intro v w hvw
  by_cases h : ∃ i, p ≤ v i
  · obtain ⟨i, hi⟩ := h
    simp [anonymousReceipt, show ∃ j, p ≤ v j from ⟨i, hi⟩,
      show ∃ j, p ≤ w j from ⟨i, hi.trans (hvw i)⟩]
  · simp only [anonymousReceipt, ite_eq_right h]
    split <;> simp [hp]

/-- Raising all buyers' values almost surely under a coupling cannot reduce expected revenue
at the same nonnegative price. This comparison does not require independent
buyers on either side of the coupling. -/
theorem integral_anonymousReceipt_le_of_coupling {ι Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X Y : Ω → ι → ℝ} {p : ℝ} (hp : 0 ≤ p)
    (hX : Integrable (fun ω => anonymousReceipt p (X ω)) μ)
    (hY : Integrable (fun ω => anonymousReceipt p (Y ω)) μ)
    (hXY : ∀ᵐ ω ∂μ, X ω ≤ Y ω) :
    ∫ ω, anonymousReceipt p (X ω) ∂μ ≤ ∫ ω, anonymousReceipt p (Y ω) ∂μ :=
  integral_mono_ae hX hY (hXY.mono (fun _ h => anonymousReceipt_mono hp h))

end MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
