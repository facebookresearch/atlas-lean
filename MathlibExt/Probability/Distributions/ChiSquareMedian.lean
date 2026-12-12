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

import MathlibExt.Probability.Distributions.ChiSquareCriticalValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The distribution function and the median of `χ²₁`

A `χ²₁` variable is the square of a standard normal variable `Z` (`gaussianReal_map_sq`), so it
is at most `c ≥ 0` exactly when `|Z| ≤ √c`. With `Φ` the standard normal cdf
(`cdf (gaussianReal 0 1)`) and `Φ⁻¹` its quantile function (`cdfQuantile (gaussianReal 0 1)`):

* `cdf_chiSquareMeasure_one`: `P(χ²₁ ≤ c) = 2 · Φ(√c) - 1` for `c ≥ 0`;
  `cdf_chiSquareMeasure_one_of_neg`: `P(χ²₁ ≤ c) = 0` for `c < 0`.
* `strictMonoOn_cdf_chiSquareMeasure_one`: `P(χ²₁ ≤ c)` is strictly increasing in `c ≥ 0`.
* `cdf_chiSquareMeasure_one_sq_cdfQuantile`: `P(χ²₁ ≤ (Φ⁻¹(3/4))²) = 1/2`.
* `isMedian_chiSquareMeasure_one_iff`: `(Φ⁻¹(3/4))²` is the unique median of `χ²₁`.
* `isMedian_chiSquareMeasure_cdfQuantile_half`: for every `p > 0`, the `1/2`-quantile of `χ²_p`
  is a median of `χ²_p`.
* `cdfQuantile_three_quarters_sq_mem_Ioo`: `0.4549 < (Φ⁻¹(3/4))² < 0.4550`.
-/

@[expose] public section

open MeasureTheory Set

namespace ProbabilityTheory

private lemma isProbabilityMeasure_chiSquareMeasure_one :
    IsProbabilityMeasure (chiSquareMeasure 1) :=
  isProbabilityMeasure_chiSquareMeasure one_pos

/-- **Distribution function of `χ²₁`.** For every real `c ≥ 0`,
`P(χ²₁ ≤ c) = 2 · Φ(√c) - 1`, where `Φ` is the standard normal cdf: a `χ²₁` variable is the
square of a standard normal variable `Z`, and `Z² ≤ c` exactly when `-√c ≤ Z ≤ √c`. -/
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

/-- **A median of a chi-square law.** For every natural number `p > 0`, the `1/2`-quantile
`m = cdfQuantile (chiSquareMeasure p) (1 / 2)` of `χ²_p` is a median of `χ²_p`: each of
`(-∞, m]` and `[m, ∞)` has probability at least `1/2`.

Source: derived here. -/
theorem isMedian_chiSquareMeasure_cdfQuantile_half {p : ℕ} (hp : 0 < p) :
    IsMedian (chiSquareMeasure p) (cdfQuantile (chiSquareMeasure p) (1 / 2)) := by
  have := isProbabilityMeasure_chiSquareMeasure hp
  have hF : cdf (chiSquareMeasure p) (cdfQuantile (chiSquareMeasure p) (1 / 2)) = 1 / 2 :=
    cdf_cdfQuantile_eq_of_continuous _ (continuous_cdf_chiSquareMeasure hp)
      ⟨by norm_num, by norm_num⟩
  refine ⟨?_, ?_⟩
  · rw [← cdf_eq_real, hF]
  · rw [← compl_Iio, probReal_compl_eq_one_sub measurableSet_Iio, measureReal_congr Iio_ae_eq_Iic,
      ← cdf_eq_real, hF]
    norm_num

/-! ### A numerical enclosure of the median -/

open Real in
/-- `Φ(x) = 1/2 + (√(2π))⁻¹ · ∫₀ˣ e^{-t²/2} dt`. -/
private lemma cdf_gaussianReal_eq_half_add_integral (x : ℝ) :
    cdf (gaussianReal 0 1) x = 1 / 2 + (√(2 * π))⁻¹ * ∫ t in (0 : ℝ)..x, rexp (-t ^ 2 / 2) := by
  have hcdf (y : ℝ) : cdf (gaussianReal 0 1) y = ∫ t in Set.Iic y, gaussianPDFReal 0 1 t := by
    rw [cdf_eq_real, measureReal_def, gaussianReal_apply_eq_integral 0 (by simp) (Set.Iic y),
      ENNReal.toReal_ofReal]
    exact setIntegral_nonneg measurableSet_Iic fun a _ => gaussianPDFReal_nonneg _ _ _
  have hsplit := intervalIntegral.integral_Iic_sub_Iic (f := gaussianPDFReal 0 1) (μ := volume)
    (a := 0) (b := x) (integrable_gaussianPDFReal _ _).integrableOn
    (integrable_gaussianPDFReal _ _).integrableOn
  rw [← hcdf x, ← hcdf 0, cdf_gaussianReal_zero] at hsplit
  have hpdf (t : ℝ) : gaussianPDFReal 0 1 t = (√(2 * π))⁻¹ * rexp (-t ^ 2 / 2) := by
    simp [gaussianPDFReal]
  rw [intervalIntegral.integral_congr (fun t _ => hpdf t),
    intervalIntegral.integral_const_mul] at hsplit
  linarith

/-- The Taylor polynomial of degree ten of `e^{-t²/2}`. -/
private noncomputable def taylorExp (t : ℝ) : ℝ :=
  1 - t ^ 2 / 2 + t ^ 4 / 8 - t ^ 6 / 48 + t ^ 8 / 384 - t ^ 10 / 3840

/-- The Taylor bound for `e^{-t²/2}` on `[-1, 1]`. -/
private lemma abs_exp_sub_taylorExp_le {t : ℝ} (ht : |t| ≤ 1) :
    |Real.exp (-t ^ 2 / 2) - taylorExp t| ≤ 7 / 276480 * t ^ 12 := by
  have hx : |(-t ^ 2 / 2)| ≤ 1 := by
    rw [abs_div, abs_neg, abs_two, abs_pow]
    have : |t| ^ 2 ≤ 1 := by nlinarith [abs_nonneg t]
    linarith
  have h := Real.exp_bound hx (n := 6) (by norm_num)
  have hsum : (∑ m ∈ Finset.range 6, (-t ^ 2 / 2) ^ m / (m.factorial : ℝ)) = taylorExp t := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, taylorExp, Nat.factorial]
    norm_num
    ring
  rw [hsum] at h
  refine h.trans (le_of_eq ?_)
  rw [abs_div, abs_neg, abs_two, abs_pow, div_pow, ← pow_mul, pow_mul, sq_abs, ← pow_mul]
  norm_num [Nat.factorial]
  ring

/-- An antiderivative of `taylorExp t + c · t¹²`, vanishing at `0`. -/
private noncomputable def taylorExpInt (c x : ℝ) : ℝ :=
  x - x ^ 3 / 6 + x ^ 5 / 40 - x ^ 7 / 336 + x ^ 9 / 3456 - x ^ 11 / 42240 + c * (x ^ 13 / 13)

private lemma hasDerivAt_taylorExpInt (c t : ℝ) :
    HasDerivAt (taylorExpInt c) (taylorExp t + c * t ^ 12) t := by
  have h := ((((((hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
    ((hasDerivAt_pow 5 t).div_const 40)).sub ((hasDerivAt_pow 7 t).div_const 336)).add
    ((hasDerivAt_pow 9 t).div_const 3456)).sub ((hasDerivAt_pow 11 t).div_const 42240)).add
    (((hasDerivAt_pow 13 t).div_const 13).const_mul c)
  convert h using 1
  · funext x
    simp only [taylorExpInt, Pi.add_apply, Pi.sub_apply]
  · simp only [taylorExp]
    push_cast
    ring

private lemma integral_taylorExp_add (c x : ℝ) :
    ∫ t in (0 : ℝ)..x, (taylorExp t + c * t ^ 12) = taylorExpInt c x := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_taylorExpInt c t)
    (Continuous.intervalIntegrable (by unfold taylorExp; fun_prop) _ _)]
  simp only [taylorExpInt]
  ring

/-- Bounds on `∫₀ˣ e^{-t²/2} dt` for `0 ≤ x ≤ 1`. -/
private lemma integral_exp_mem {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    taylorExpInt (-(7 / 276480)) x ≤ ∫ t in (0 : ℝ)..x, Real.exp (-t ^ 2 / 2) ∧
      ∫ t in (0 : ℝ)..x, Real.exp (-t ^ 2 / 2) ≤ taylorExpInt (7 / 276480) x := by
  have hb (t : ℝ) (ht : t ∈ Icc 0 x) := abs_le.1 (abs_exp_sub_taylorExp_le (t := t)
    (by rw [abs_of_nonneg ht.1]; exact ht.2.trans hx1))
  have hcont : Continuous fun t : ℝ => Real.exp (-t ^ 2 / 2) := by fun_prop
  constructor
  · rw [← integral_taylorExp_add]
    refine intervalIntegral.integral_mono_on hx0
      (Continuous.intervalIntegrable (by unfold taylorExp; fun_prop) _ _)
      (hcont.intervalIntegrable _ _) fun t ht => ?_
    linarith [(hb t ht).1]
  · rw [← integral_taylorExp_add]
    refine intervalIntegral.integral_mono_on hx0 (hcont.intervalIntegrable _ _)
      (Continuous.intervalIntegrable (by unfold taylorExp; fun_prop) _ _) fun t ht => ?_
    linarith [(hb t ht).2]

open Real in
private lemma sqrt_two_pi_pos : 0 < √(2 * π) := Real.sqrt_pos.2 (by positivity)

open Real in
/-- `Φ(0.67447) < 3/4`. -/
private lemma cdf_gaussianReal_lt_three_quarters : cdf (gaussianReal 0 1) 0.67447 < 3 / 4 := by
  have hI := (integral_exp_mem (x := 0.67447) (by norm_num) (by norm_num)).2
  have hU : 4 * taylorExpInt (7 / 276480) 0.67447 < √(2 * π) := by
    rw [Real.lt_sqrt (by unfold taylorExpInt; norm_num)]
    have := Real.pi_gt_d6
    unfold taylorExpInt
    norm_num
    linarith
  rw [cdf_gaussianReal_eq_half_add_integral]
  have h := sqrt_two_pi_pos
  have : (√(2 * π))⁻¹ * ∫ t in (0 : ℝ)..0.67447, rexp (-t ^ 2 / 2) < 1 / 4 := by
    rw [← div_eq_inv_mul, div_lt_iff₀ h]
    linarith
  linarith

open Real in
/-- `3/4 < Φ(0.67453)`. -/
private lemma three_quarters_lt_cdf_gaussianReal : 3 / 4 < cdf (gaussianReal 0 1) 0.67453 := by
  have hI := (integral_exp_mem (x := 0.67453) (by norm_num) (by norm_num)).1
  have hL : √(2 * π) < 4 * taylorExpInt (-(7 / 276480)) 0.67453 := by
    rw [Real.sqrt_lt' (by unfold taylorExpInt; norm_num)]
    have := Real.pi_lt_d6
    unfold taylorExpInt
    norm_num
    linarith
  rw [cdf_gaussianReal_eq_half_add_integral]
  have h := sqrt_two_pi_pos
  have : 1 / 4 < (√(2 * π))⁻¹ * ∫ t in (0 : ℝ)..0.67453, rexp (-t ^ 2 / 2) := by
    rw [← div_eq_inv_mul, lt_div_iff₀ h]
    linarith
  linarith

/-- **The median of `χ²₁` lies between `0.4549` and `0.4550`.** With `Φ⁻¹` the standard normal
quantile function, `0.4549 < (Φ⁻¹(3/4))² < 0.4550`. The bounds follow from
`Φ(0.67447) < 3/4 < Φ(0.67453)`, which a Taylor polynomial of `e^{-t²/2}` and the bounds
`3.141592 < π < 3.141593` give. -/
theorem cdfQuantile_three_quarters_sq_mem_Ioo :
    cdfQuantile (gaussianReal 0 1) (3 / 4) ^ 2 ∈ Ioo (0.4549 : ℝ) 0.4550 := by
  set q := cdfQuantile (gaussianReal 0 1) (3 / 4)
  have hmono := strictMono_cdf_gaussianReal 0 (one_ne_zero : (1 : NNReal) ≠ 0)
  have h1 : 0.67447 < q := by
    by_contra h
    push Not at h
    have := hmono.monotone h
    linarith [cdf_gaussianReal_lt_three_quarters, cdf_cdfQuantile_three_quarters]
  have h2 : q < 0.67453 := by
    by_contra h
    push Not at h
    have := hmono.monotone h
    linarith [three_quarters_lt_cdf_gaussianReal, cdf_cdfQuantile_three_quarters]
  constructor <;> nlinarith

end ProbabilityTheory
