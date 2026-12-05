/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation.RevenueCurve
public import MathlibExt.GameTheory.MechanismDesign.VirtualWelfare
import Mathlib.Tactic.Linarith

@[expose] public section

/-! # Acceptance probabilities of a value law with a density

For bidder `i` with a continuous positive probability density `f i` on `[a i, b i]`
(`a i < b i`, `∫_{a i}^{b i} f i = 1`), the value law `valueLaw f a b i` (of `VirtualWelfare`)
gives the price `v` the acceptance probability `μ.real (Ici v)`, buying at equality. This file
identifies it with the sale probability `survival (f i) (a i) v` on `[a i, b i]`
(`valueLaw_real_Ici`), with `1` at or below `a i` and `0` above `b i`, and proves the facts a
law-based revenue curve `q ↦ q * sup {v | q ≤ μ.real (Ici v)}` needs to agree with
`IsDensityRevenueCurve`: every quantile `q ∈ (0, 1]` has a highest price `v` accepted with
probability `q`, in the sense that `v` is accepted with probability `q` and every strictly
higher price with probability below `q`, and `R q = v * q`
(`exists_acceptProb_eq_of_isDensityRevenueCurve`). The price need not be unique: lower prices
can also be accepted with probability `q`, as every price at or below `a i` is for `q = 1`.
With `0 ≤ a i` the law puts no mass on negative values (`valueLaw_Iio_zero`).

These are the hypotheses a revenue bound stated for laws (rather than densities) asks for, so
such a bound applies to the density class of this directory without positing any comparison.
-/

namespace MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation

open MeasureTheory Set
open MathlibExt.GameTheory.MechanismDesign.SingleParameter

variable {ι : Type*} (f : ι → ℝ → ℝ) (a b : ι → ℝ) (i : ι)

/-- **Prices at or below the support are accepted surely.** For ordered endpoints
`a i < b i` and a continuous positive density `f i` of total mass one on `[a i, b i]`, every
price `v ≤ a i` is accepted with probability `1`. -/
theorem valueLaw_apply_Ici_of_le_left {v : ℝ} (hv : v ≤ a i) (hab : a i < b i)
    (hfc : ContinuousOn (f i) (Icc (a i) (b i))) (hfpos : ∀ t ∈ Icc (a i) (b i), 0 < f i t)
    (hf1 : ∫ t in a i..b i, f i t = 1) :
    (valueLaw f a b i).real (Ici v) = 1 := by
  have := isProbabilityMeasure_valueLaw hab hfc hfpos hf1 (f := f)
  have hsub : (valueLaw f a b i) (Ici v)ᶜ = 0 := by
    unfold valueLaw
    refine withDensity_absolutelyContinuous _ _ ?_
    rw [Measure.restrict_apply measurableSet_Ici.compl]
    have : (Ici v)ᶜ ∩ Icc (a i) (b i) = ∅ := by
      ext t; simp only [mem_inter_iff, mem_compl_iff, mem_Ici, not_le, mem_Icc,
        mem_empty_iff_false, iff_false, not_and]
      intro h1 h2; linarith
    rw [this, measure_empty]
  rw [measureReal_def, prob_compl_eq_zero_iff measurableSet_Ici |>.1 hsub]
  simp

/-- **Acceptance probability on the support.** For a weight `f i` that is continuous and
positive on `[a i, b i]` and integrates to `1` there, the value law accepts each price
`v ∈ [a i, b i]` with probability `survival (f i) (a i) v = 1 - ∫_{a i}^v f i`. The
normalization is needed: for `f i = 2` on `[0, 1]` and `v = 1/2` the left side is `1` and the
right side `0`. -/
theorem valueLaw_real_Ici {v : ℝ} (hv : v ∈ Icc (a i) (b i))
    (hfc : ContinuousOn (f i) (Icc (a i) (b i))) (hfpos : ∀ t ∈ Icc (a i) (b i), 0 < f i t)
    (hf1 : ∫ t in a i..b i, f i t = 1) :
    (valueLaw f a b i).real (Ici v) = survival (f i) (a i) v := by
  unfold valueLaw
  rw [measureReal_def, withDensity_apply _ measurableSet_Ici,
    Measure.restrict_restrict measurableSet_Ici]
  have hset : Ici v ∩ Icc (a i) (b i) = Icc v (b i) := by
    ext t; simp only [mem_inter_iff, mem_Ici, mem_Icc]
    constructor
    · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, hv.1.trans h1, h2⟩
  rw [hset]
  have hfcv : ContinuousOn (f i) (Icc v (b i)) := hfc.mono (Icc_subset_Icc_left hv.1)
  have hInt : Integrable (f i) (volume.restrict (Icc v (b i))) := hfcv.integrableOn_Icc
  have hnn : 0 ≤ᵐ[volume.restrict (Icc v (b i))] (f i) :=
    ae_restrict_of_forall_mem measurableSet_Icc fun t ht =>
      (hfpos t ⟨hv.1.trans ht.1, ht.2⟩).le
  rw [← ofReal_integral_eq_lintegral_ofReal hInt hnn, ENNReal.toReal_ofReal
    (integral_nonneg_of_ae hnn)]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hv.2]
  have hfa : IntervalIntegrable (f i) volume (a i) v :=
    (hfc.mono (Icc_subset_Icc_right hv.2)).intervalIntegrable_of_Icc hv.1
  have hfb : IntervalIntegrable (f i) volume v (b i) := hfcv.intervalIntegrable_of_Icc hv.2
  have := intervalIntegral.integral_add_adjacent_intervals hfa hfb
  unfold survival
  linarith

/-- **No acceptance above the support.** For any weight `f i`, a price above `b i` is accepted
with probability `0`. -/
theorem valueLaw_real_Ici_of_lt {w : ℝ} (hw : b i < w) :
    (valueLaw f a b i).real (Ici w) = 0 := by
  unfold valueLaw
  rw [measureReal_def, withDensity_apply _ measurableSet_Ici,
    Measure.restrict_restrict measurableSet_Ici]
  have : Ici w ∩ Icc (a i) (b i) = ∅ := by
    ext t; simp only [mem_inter_iff, mem_Ici, mem_Icc, mem_empty_iff_false, iff_false, not_and]
    intro h1 _ h3; linarith
  rw [this, Measure.restrict_empty, lintegral_zero_measure]
  rfl

/-- **No negative values.** If `0 ≤ a i`, the value law gives `Iio 0` measure zero. -/
theorem valueLaw_Iio_zero (ha : 0 ≤ a i) : valueLaw f a b i (Iio 0) = 0 := by
  unfold valueLaw
  refine withDensity_absolutelyContinuous _ _ ?_
  rw [Measure.restrict_apply measurableSet_Iio]
  have : Iio (0 : ℝ) ∩ Icc (a i) (b i) = ∅ := by
    ext t; simp only [mem_inter_iff, mem_Iio, mem_Icc, mem_empty_iff_false, iff_false, not_and]
    intro h1 h2; linarith
  rw [this, measure_empty]

/-- **The highest price with a given acceptance probability.** For ordered endpoints
`a i < b i`, a continuous positive density `f i` of total mass one on `[a i, b i]` and
`q ∈ (0, 1]`, there is a price `v` accepted with probability `q` such that every strictly
higher price is accepted with probability below `q`, and every revenue curve `R` of `f i`
(`IsDensityRevenueCurve`) satisfies `R q = v * q`. Lower prices may also be accepted with
probability `q`: for the uniform law on `[1, 2]` and `q = 1`, the prices `0` and `1` are both
accepted with probability `1`. -/
theorem exists_acceptProb_eq_of_isDensityRevenueCurve (hab : a i < b i)
    (hfc : ContinuousOn (f i) (Icc (a i) (b i))) (hfpos : ∀ t ∈ Icc (a i) (b i), 0 < f i t)
    (hf1 : ∫ t in a i..b i, f i t = 1) {R : ℝ → ℝ}
    (hR : IsDensityRevenueCurve (f i) (a i) (b i) R) {q : ℝ} (hq : q ∈ Ioc (0 : ℝ) 1) :
    ∃ v, (valueLaw f a b i).real (Ici v) = q ∧
      (∀ w, v < w → (valueLaw f a b i).real (Ici w) < q) ∧ R q = v * q := by
  obtain ⟨v, hv, hvq⟩ := surjOn_survival (hfc) hf1 hab (Ioc_subset_Icc_self hq)
  refine ⟨v, by rw [valueLaw_real_Ici f a b i hv hfc hfpos hf1, hvq], fun w hw => ?_, ?_⟩
  · by_cases hwb : w ≤ b i
    · have hw' : w ∈ Icc (a i) (b i) := ⟨hv.1.trans hw.le, hwb⟩
      rw [valueLaw_real_Ici f a b i hw' hfc hfpos hf1, ← hvq]
      exact survival_strictAntiOn hfc hfpos hv hw' hw
    · rw [valueLaw_real_Ici_of_lt f a b i (not_le.1 hwb)]; exact hq.1
  · rw [← hvq, hR v hv]

end MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation
