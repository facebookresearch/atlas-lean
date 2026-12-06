/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import MathlibExt.Probability.Statistics.WilcoxonSignOrbit
import Mathlib.Probability.CDF
import Mathlib.Tactic.NormNum

/-!
# The Gaussian null law of the Wilcoxon signed-rank statistic

A nondegenerate centered Gaussian is atomless and invariant under reflection,
so the exact null law for independent continuous symmetric differences applies.

## References

* F. Wilcoxon, "Individual comparisons by ranking methods", *Biometrics Bulletin*
  1(6) (1945), pp. 80–81 and Table II, [DOI: 10.2307/3001968](https://doi.org/10.2307/3001968).
  This is the source for the paired signed-rank test and its Gaussian null;
  the point-mass formula below follows from the sign-orbit law.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal
open MathlibExt.Probability.Statistics
open WilcoxonSignOrbit (signedRankStatistic)

private theorem continuous_cdf_of_nullSingletonClass (ν : Measure ℝ)
    [IsProbabilityMeasure ν] [NullSingletonClass ν] : Continuous (cdf ν : ℝ → ℝ) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have hjump : ENNReal.ofReal (cdf ν x - Function.leftLim (cdf ν) x) = 0 := by
    rw [← (cdf ν).measure_singleton, measure_cdf, measure_singleton]
  have hleft : Function.leftLim (cdf ν) x = cdf ν x :=
    le_antisymm ((cdf ν).mono.leftLim_le le_rfl) (sub_nonpos.mp (ENNReal.ofReal_eq_zero.mp hjump))
  rw [continuousAt_iff_continuous_left_right]
  refine ⟨?_, (cdf ν).right_continuous x⟩
  rw [← continuousWithinAt_Iio_iff_Iic]
  exact ((cdf ν).mono.continuousWithinAt_Iio_iff_leftLim_eq).mpr hleft

private theorem noAtoms_of_nullSingletonClass_real (μ : Measure ℝ)
    [IsFiniteMeasure μ] [NullSingletonClass μ] : NoAtoms μ := by
  refine ⟨fun s hs => ?_⟩
  -- The normalized restriction to a putative atom still has a continuous CDF.
  let ν : Measure ℝ := (μ s)⁻¹ • μ.restrict s
  have hnorm : (μ s)⁻¹ * μ s = 1 := ENNReal.inv_mul_cancel hs.pos.ne' (measure_ne_top μ s)
  let : IsProbabilityMeasure ν := ⟨by simpa [ν, smul_apply] using hnorm⟩
  let : NullSingletonClass ν := ⟨fun x => by simp [ν]⟩
  have hlo : ∀ᶠ x : ℝ in atBot, cdf ν x ≤ (1 / 2 : ℝ) :=
    ((tendsto_cdf_atBot ν).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono
      fun _ hx => le_of_lt hx
  have hhi : ∀ᶠ x : ℝ in atTop, (1 / 2 : ℝ) ≤ cdf ν x :=
    ((tendsto_cdf_atTop ν).eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).mono
      fun _ hx => le_of_lt hx
  obtain ⟨x, hx⟩ :=
    intermediate_value_univ₂_eventually₂ (continuous_cdf_of_nullSingletonClass ν)
      continuous_const hlo hhi
  -- This cut has half the normalized mass, whereas a subset of an atom has zero or full mass.
  have hcut : (μ s)⁻¹ * μ (Iic x ∩ s) = ENNReal.ofReal (1 / 2 : ℝ) := by
    simpa only [ofReal_cdf, ν, smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Iic]
      using congrArg ENNReal.ofReal hx
  rcases hs.measure_eq_zero_or_eq (t := Iic x ∩ s) inter_subset_right with hzero | hfull
  · rw [hzero, mul_zero] at hcut
    exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne' hcut.symm
  · rw [hfull, hnorm] at hcut
    have hcut' := congrArg ENNReal.toReal hcut
    rw [ENNReal.toReal_one, ENNReal.toReal_ofReal (by norm_num)] at hcut'
    norm_num at hcut'

namespace WantedExt.Probability.Statistics.WilcoxonSignedRankWanted

/-- **Wilcoxon's normal null.** Let `μ` be a probability measure, `σ² > 0`, and
`D_1, …, D_n : Ω → ℝ` independent measurable random variables, each Gaussian with mean `0` and
variance `σ²`. Then for every `t`, `P(W⁺ = t) = c_n(t) / 2ⁿ`.

Sources: F. Wilcoxon, "Individual comparisons by ranking methods", Biometrics Bull. 1 (1945) 80–83.
-/
public theorem measureReal_signedRankStatistic_eq_of_gaussian {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ} (D : Fin n → Ω → ℝ)
    (hD : ∀ i, Measurable (D i)) (hind : iIndepFun D μ) (σsq : NNReal) (hσ : 0 < σsq)
    (hlaw : ∀ i, μ.map (D i) = gaussianReal 0 σsq) (t : ℕ) :
    μ.real {ω | signedRankStatistic (fun i => D i ω) = t} =
      WilcoxonSubsetSumMoments.subsetSumCount n t / (2 : ℝ) ^ n := by
  let : NullSingletonClass (gaussianReal 0 σsq) := nullSingletonClass_gaussianReal hσ.ne'
  refine WilcoxonSignOrbit.measureReal_signedRankStatistic_eq μ D hD hind ?_ ?_ t
  · intro i
    rw [hlaw i]
    exact noAtoms_of_nullSingletonClass_real (gaussianReal 0 σsq)
  · intro i
    change μ.map (D i) = μ.map ((fun x : ℝ => -x) ∘ D i)
    rw [← Measure.map_map measurable_neg (hD i), hlaw i, gaussianReal_map_neg, neg_zero]

end WantedExt.Probability.Statistics.WilcoxonSignedRankWanted
