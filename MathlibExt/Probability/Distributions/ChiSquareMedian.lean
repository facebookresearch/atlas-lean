/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.ChiSquare
public import MathlibExt.Probability.Distributions.GaussianCdf
public import MathlibExt.Probability.Median

/-!
# The distribution function and the median of `χ²₁`

A `χ²₁` variable is the square of a standard normal variable `Z` (`gaussianReal_map_sq`), so it
is at most `c ≥ 0` exactly when `|Z| ≤ √c`. With `Φ` the standard normal cdf
(`cdf (gaussianReal 0 1)`) and `Φ⁻¹` its quantile function (`cdfQuantile (gaussianReal 0 1)`):

* `cdf_chiSquareMeasure_one`: `P(χ²₁ ≤ c) = 2 Φ(√c) - 1` for `c ≥ 0`;
  `cdf_chiSquareMeasure_one_of_neg`: `P(χ²₁ ≤ c) = 0` for `c < 0`.
* `strictMonoOn_cdf_chiSquareMeasure_one`: `P(χ²₁ ≤ c)` is strictly increasing in `c ≥ 0`.
* `cdf_chiSquareMeasure_one_sq_cdfQuantile`: `P(χ²₁ ≤ (Φ⁻¹(3/4))²) = 1/2`.
* `isMedian_chiSquareMeasure_one_iff`: `(Φ⁻¹(3/4))²` is the unique median of `χ²₁`.
-/

@[expose] public section

open MeasureTheory Set

namespace ProbabilityTheory

private lemma isProbabilityMeasure_chiSquareMeasure_one :
    IsProbabilityMeasure (chiSquareMeasure 1) :=
  isProbabilityMeasure_chiSquareMeasure one_pos

/-- **Distribution function of `χ²₁`.** For every real `c ≥ 0`,
`P(χ²₁ ≤ c) = 2 Φ(√c) - 1`, where `Φ` is the standard normal cdf: a `χ²₁` variable is the square
of a standard normal variable `Z`, and `Z² ≤ c` exactly when `-√c ≤ Z ≤ √c`. -/
theorem cdf_chiSquareMeasure_one {c : ℝ} (hc : 0 ≤ c) :
    cdf (chiSquareMeasure 1) c = 2 * cdf (gaussianReal 0 1) √c - 1 := by
  have := isProbabilityMeasure_chiSquareMeasure_one
  have := nullSingletonClass_gaussianReal (μ := 0) (one_ne_zero : (1 : NNReal) ≠ 0)
  have hpre : (fun x : ℝ => x ^ 2) ⁻¹' Iic c = Icc (-√c) √c := by
    ext x
    simp only [mem_preimage, mem_Iic, mem_Icc]
    exact Real.sq_le hc
  have hle : -√c ≤ √c := by linarith [Real.sqrt_nonneg c]
  rw [cdf_eq_real, ← gaussianReal_map_sq, map_measureReal_apply (by fun_prop) measurableSet_Iic,
    hpre, ← measureReal_congr Ioc_ae_eq_Icc, measureReal_def,
    MathlibExt.Probability.CdfContinuityPoints.measure_Ioc_eq_ofReal_cdf,
    ENNReal.toReal_ofReal (sub_nonneg.2 (monotone_cdf _ hle)), cdf_gaussianReal_neg]
  ring

/-- **`χ²₁` puts no mass below `0`.** For every real `c < 0`, `P(χ²₁ ≤ c) = 0`, since a square
is never negative. -/
theorem cdf_chiSquareMeasure_one_of_neg {c : ℝ} (hc : c < 0) :
    cdf (chiSquareMeasure 1) c = 0 := by
  have := isProbabilityMeasure_chiSquareMeasure_one
  have hpre : (fun x : ℝ => x ^ 2) ⁻¹' Iic c = ∅ := by
    ext x
    simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
    exact hc.trans_le (sq_nonneg x)
  rw [cdf_eq_real, ← gaussianReal_map_sq, map_measureReal_apply (by fun_prop) measurableSet_Iic,
    hpre, measureReal_empty]

/-- The standard normal quantile at `3/4` is positive. -/
private lemma cdfQuantile_three_quarters_pos : 0 < cdfQuantile (gaussianReal 0 1) (3 / 4) :=
  cdfQuantile_gaussianReal_pos ⟨by norm_num, by norm_num⟩

/-- The standard normal cdf at its quantile at `3/4` is `3/4`. -/
private lemma cdf_cdfQuantile_three_quarters :
    cdf (gaussianReal 0 1) (cdfQuantile (gaussianReal 0 1) (3 / 4)) = 3 / 4 :=
  cdf_cdfQuantile_eq_of_continuous _ (continuous_cdf_gaussianReal 0 one_ne_zero)
    ⟨by norm_num, by norm_num⟩

/-- **`(Φ⁻¹(3/4))²` splits `χ²₁` in half.** With `Φ⁻¹` the standard normal quantile,
`P(χ²₁ ≤ (Φ⁻¹(3/4))²) = 2 · (3/4) - 1 = 1/2`. -/
theorem cdf_chiSquareMeasure_one_sq_cdfQuantile :
    cdf (chiSquareMeasure 1) (cdfQuantile (gaussianReal 0 1) (3 / 4) ^ 2) = 1 / 2 := by
  rw [cdf_chiSquareMeasure_one (sq_nonneg _), Real.sqrt_sq cdfQuantile_three_quarters_pos.le,
    cdf_cdfQuantile_three_quarters]
  norm_num

/-- **The distribution function of `χ²₁` is strictly increasing on `[0, ∞)`.** For reals
`0 ≤ a < b`, `P(χ²₁ ≤ a) < P(χ²₁ ≤ b)`, since `Φ` is strictly increasing and `√a < √b`. -/
theorem strictMonoOn_cdf_chiSquareMeasure_one :
    StrictMonoOn (cdf (chiSquareMeasure 1)) (Ici 0) := by
  intro a ha b hb hab
  rw [cdf_chiSquareMeasure_one ha, cdf_chiSquareMeasure_one hb]
  have := strictMono_cdf_gaussianReal 0 (one_ne_zero : (1 : NNReal) ≠ 0)
    (Real.sqrt_lt_sqrt ha hab)
  linarith

/-- **The median of `χ²₁`.** A real number `m` is a median of `χ²₁` (each of `(-∞, m]` and
`[m, ∞)` has probability at least `1/2`) if and only if `m = (Φ⁻¹(3/4))²`, where `Φ⁻¹` is the
standard normal quantile function: `χ²₁` has exactly one median, `(Φ⁻¹(3/4))²`. -/
theorem isMedian_chiSquareMeasure_one_iff {m : ℝ} :
    IsMedian (chiSquareMeasure 1) m ↔ m = cdfQuantile (gaussianReal 0 1) (3 / 4) ^ 2 := by
  have := isProbabilityMeasure_chiSquareMeasure_one
  set m₁ := cdfQuantile (gaussianReal 0 1) (3 / 4) ^ 2 with hm₁
  have hm₁0 : 0 ≤ m₁ := sq_nonneg _
  have hF : cdf (chiSquareMeasure 1) m₁ = 1 / 2 := cdf_chiSquareMeasure_one_sq_cdfQuantile
  -- `P(χ²₁ ≥ x) = 1 - F(x)`, as `χ²₁` has no atoms.
  have hIci (x : ℝ) : (chiSquareMeasure 1).real (Ici x) = 1 - cdf (chiSquareMeasure 1) x := by
    rw [← compl_Iio, probReal_compl_eq_one_sub measurableSet_Iio, measureReal_congr Iio_ae_eq_Iic,
      cdf_eq_real]
  constructor
  · rintro ⟨h1, h2⟩
    rw [← cdf_eq_real] at h1
    rw [hIci] at h2
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rcases lt_or_ge m 0 with hneg | hnn
      · rw [cdf_chiSquareMeasure_one_of_neg hneg] at h1
        norm_num at h1
      · have := strictMonoOn_cdf_chiSquareMeasure_one hnn hm₁0 hlt
        linarith
    · have := strictMonoOn_cdf_chiSquareMeasure_one hm₁0 (hm₁0.trans hgt.le) hgt
      linarith
  · rintro rfl
    refine ⟨?_, ?_⟩
    · rw [← cdf_eq_real, hF]
    · rw [hIci, hF]
      norm_num

end ProbabilityTheory
