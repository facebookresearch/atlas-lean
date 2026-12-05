/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.AnonymousPostedPrice
public import MathlibExt.GameTheory.MechanismDesign.ThresholdChordPricing

/-! # Expected anonymous-pricing revenue against the ex ante relaxation

Composes the product formula for the expected receipt of a common posted price under
independent marginals (`expectedAnonymousRevenue_eq`) with the threshold/chord bound
(`quarter_exAnteObjective_le_anonymousPrice`). For independent bidders with regular,
nonnegative, possibly different value laws and an ex ante feasible quantile vector with
objective `E > 0`, posting `E / 2` earns at least `E / 4` in expectation under the product
law; hence the ex ante relaxation is at most four times any bound on expected
anonymous-pricing revenue.

Source: Alaei, Hartline, Niazadeh, Pountourakis and Yuan, “Optimal auctions vs. anonymous
pricing”, *Games and Economic Behavior* 118 (2019), §§2–4, for the objects. The factor-four
argument is a coarse threshold/chord argument, not the proof of their sharp Thm 3.1.
-/

@[expose] public section

open Set MeasureTheory

namespace MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

variable {ι : Type*} [Fintype ι]

/-- **Anonymous pricing earns a quarter of the ex ante objective.** Under the product of
regular nonnegative marginals, the expected receipt of the common price `E / 2` is at least
`E / 4`, where `E > 0` is the ex ante objective of a feasible quantile vector. -/
theorem quarter_exAnteObjective_le_expectedAnonymousRevenue (μ : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (h0 : ∀ i, μ i (Iio 0) = 0)
    (hreg : ∀ i, IsRegular (μ i)) {q : ι → ℝ} (hq0 : ∀ i, 0 ≤ q i) (hq : ∑ i, q i ≤ 1)
    (hE : 0 < exAnteObjective μ q) :
    exAnteObjective μ q / 4 ≤
      ∫ v, anonymousReceipt (exAnteObjective μ q / 2) v ∂Measure.pi μ := by
  rw [expectedAnonymousRevenue_eq]
  exact quarter_exAnteObjective_le_anonymousPrice μ h0 hreg hq0 hq hE

/-- For independent nonnegative regular values, a bound `A` on expected receipts at every
nonnegative common price bounds the objective of each feasible quantile vector by `4 * A`. -/
theorem exAnteObjective_le_four_mul_of_expectedAnonymousRevenue_le (μ : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (h0 : ∀ i, μ i (Iio 0) = 0)
    (hreg : ∀ i, IsRegular (μ i)) {q : ι → ℝ} (hq0 : ∀ i, 0 ≤ q i) (hq : ∑ i, q i ≤ 1)
    {A : ℝ} (hA : ∀ p, 0 ≤ p → ∫ v, anonymousReceipt p v ∂Measure.pi μ ≤ A) :
    exAnteObjective μ q ≤ 4 * A :=
  exAnteObjective_le_four_mul μ h0 hreg hq0 hq (fun p hp => by
    rw [← expectedAnonymousRevenue_eq]
    exact hA p hp)

/-- For independent nonnegative value laws, `ExAnteRelaxation.exAnteRevenue R ≤ 4 * A` if
`A` bounds the expected seller receipt `∫ v, anonymousReceipt p v ∂Measure.pi μ` at every price
`p ≥ 0`. Each `R i` must be concave on `[0, 1]` and vanish at `0`; at each `q ∈ (0, 1]` there
must be a price `v` that sells with probability `q`, every higher price sells with probability
less than `q`, and `R i q = v * q`. -/
theorem sSup_exAnte_le_four_mul_of_expectedAnonymousRevenue_le (μ : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (h0 : ∀ i, μ i (Iio 0) = 0) {R : ι → ℝ → ℝ}
    (hconc : ∀ i, ConcaveOn ℝ (Icc (0 : ℝ) 1) (R i)) (hR0 : ∀ i, R i 0 = 0)
    (hraw : ∀ i, ∀ q ∈ Ioc (0 : ℝ) 1, ∃ v, acceptProb (μ i) v = q ∧
      (∀ w, v < w → acceptProb (μ i) w < q) ∧ R i q = v * q) {A : ℝ}
    (hA : ∀ p, 0 ≤ p → ∫ v, anonymousReceipt p v ∂Measure.pi μ ≤ A) :
    ExAnteRelaxation.exAnteRevenue R ≤ 4 * A :=
  sSup_exAnte_le_four_mul_of_rawCurve μ h0 hconc hR0 hraw (fun p hp => by
    rw [← expectedAnonymousRevenue_eq]
    exact hA p hp)

end MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
