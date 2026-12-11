/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Distributions.SnedecorF
public import MathlibExt.Probability.Quantile
public import MathlibExt.Probability.Distributions.ChiSquareCriticalValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# Upper critical values of the two-numerator-degree Fisher distribution
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped ENNReal Interval

namespace ProbabilityTheory.SnedecorF

/-- The cumulative probability of `F(2,k)` at a nonnegative coordinate `x` is
`1 − (1+2x/k)^(−k/2)`.
Hypothesis: `k` is a positive denominator degree of freedom.
Hypothesis: `x` is nonnegative.
Sources: Casella and Berger, *Statistical Inference*, 2nd ed., Definition 5.3.6; integration
of the two-numerator-degree density is derived here. -/
theorem two_df_cdf {k : ℕ} (hk : 0 < k) {x : ℝ} (hx : 0 ≤ x) :
    cdf (snedecorFMeasure 2 k) x = 1 - (1 + 2 * x / k) ^ (-(k : ℝ) / 2) := by
  have := isProbabilityMeasure_snedecorFMeasure (show 0 < 2 by decide) hk
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  let g : ℝ → ℝ := fun t => (1 + 2 * t / k) ^ (-(k : ℝ) / 2 - 1)
  have hn (t : ℝ) (ht : 0 ≤ t) : 0 < 1 + 2 * t / k := by positivity
  have hc : ContinuousOn g (Icc 0 x) := by
    intro t ht
    have hb : ContinuousAt (fun u : ℝ => 1 + 2 * u / k) t := by fun_prop
    exact (hb.rpow_const (p := -(k : ℝ) / 2 - 1) (Or.inl (hn t ht.1).ne')).continuousWithinAt
  have hInt : IntervalIntegrable g volume 0 x := ContinuousOn.intervalIntegrable_of_Icc hx hc
  have hpos : 0 ≤ᵐ[volume.restrict (Ioc 0 x)] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact Real.rpow_nonneg (hn t ht.1.le).le _
  have hpdf : snedecorFMeasure 2 k = volume.withDensity
      (fun t => (Ioi (0 : ℝ)).indicator (fun u => ENNReal.ofReal (g u)) t) := by
    unfold snedecorFMeasure
    congr 1; funext t; by_cases ht : 0 < t
    · rw [Set.indicator_of_mem ht]; simp only [ht, ↓reduceIte, Nat.cast_ofNat]
      congr 1
      have hG := Real.Gamma_add_one (show (k : ℝ) / 2 ≠ 0 by positivity)
      rw [show ((2 : ℝ) + k) / 2 = (k : ℝ) / 2 + 1 by ring, hG]
      norm_num [g, show -((2 : ℝ) + k) / 2 = -(k : ℝ) / 2 - 1 by ring]
      field_simp [ne_of_gt (Real.Gamma_pos_of_pos (show 0 < (k : ℝ) / 2 by positivity))]
      congr 1
    · simp [ht]
  rw [cdf_eq_real, measureReal_def, hpdf, withDensity_apply _ measurableSet_Iic,
    lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
    show Ioi (0 : ℝ) ∩ Iic x = Ioc 0 x from rfl,
    ← ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx).1 hInt) hpos,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hpos), ← intervalIntegral.integral_of_le hx]
  let H := fun t : ℝ => 1 - (1 + 2 * t / k) ^ (-(k : ℝ) / 2)
  have hder (t : ℝ) (ht : t ∈ [[(0 : ℝ),x]]) : HasDerivAt H (g t) t := by
    have ht' : 0 ≤ t := (uIcc_of_le hx ▸ ht).1
    have h1 : HasDerivAt (fun s : ℝ => 1 + 2 * s / k) (2 / k) t := by
      convert ((((hasDerivAt_id t).const_mul 2).div_const k).const_add 1) using 1 <;> norm_num
    convert (h1.rpow_const (p := -(k : ℝ) / 2) (Or.inl (hn t ht').ne')).const_sub (1 : ℝ) using 1
    dsimp [g]; field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hInt]; simp [H]

/-- The upper `α` critical value of `F(2,k)` is `k/2 (exp(−2 log(α)/k)−1)`.
Hypothesis: the denominator degree of freedom `k` is positive.
Hypothesis: the real tail probability `α` is strictly between zero and one.
Sources: Casella and Berger, *Statistical Inference*, 2nd ed., Definition 5.3.6; inversion
of the two-degree cumulative distribution is derived here. -/
theorem fQuantile_two {k : ℕ} (hk : 0 < k) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    cdfQuantile (snedecorFMeasure 2 k) (1 - α) = k / 2 * (exp (-(2 * log α) / k) - 1) := by
  let μ := snedecorFMeasure 2 k
  have : IsProbabilityMeasure μ := isProbabilityMeasure_snedecorFMeasure (by decide) hk
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hα' := log_neg hα.1 hα.2
  let t := (k : ℝ) / 2 * (exp (-(2 * log α) / k) - 1)
  have he : 1 < exp (-(2 * log α) / k) := one_lt_exp_iff.mpr (div_pos (by linarith) hk')
  have ht : 0 < t := mul_pos (by positivity) (by linarith)
  have hu : 1 - α ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hα.2],by linarith [hα.1]⟩
  have hlevel : cdf μ t = 1 - α := by
    rw [two_df_cdf hk ht.le]
    have hb : 1 + 2 * t / k = exp (-(2 * log α) / k) := by dsimp [t]; field_simp; ring
    rw [hb, ← exp_mul, show -(2 * log α) / k * (-(k : ℝ) / 2) = log α by field_simp, exp_log hα.1]
  apply le_antisymm ((cdfQuantile_le_iff μ hu).2 hlevel.ge)
  by_contra! h
  let q := cdfQuantile μ (1 - α)
  have hq : 0 < q := by
    by_contra! hn
    have h0 := (monotone_cdf μ hn).trans_eq (two_df_cdf hk (le_refl 0))
    simp at h0
    linarith [cdfQuantile_mem μ hu, hu.1]
  have hstrict : cdf μ q < cdf μ t := by
    rw [two_df_cdf hk hq.le, two_df_cdf hk ht.le]
    apply sub_lt_sub_left
    apply Real.rpow_lt_rpow_of_neg (by positivity) _ (by linarith)
    linarith [(div_lt_div_iff_of_pos_right hk').2 (show 2 * q < 2 * t by linarith)]
  linarith [cdfQuantile_mem μ hu]


/-- The square-root-sample-size Wald statistic's two-dimensional Hotelling cutoff tends to
the chi-square critical value, with no normal approximation to the finite-sample `F` quantile.
Hypothesis: the real tail level `α` is strictly between zero and one.
Sources: Willis, arXiv:1607.08288v2, §4, (4); the two-degree limit is derived here. -/
theorem scaled_cutoff_tendsto {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ => (n : ℝ) * (2 * ((n : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 2)) *
      cdfQuantile (snedecorFMeasure 2 (n - 2)) (1 - α))) atTop
      (𝓝 (chiSquareCriticalValue 2 α)) := by
  let c := -(2 * log α)
  rw [chiSquareCriticalValue_two hα, show -2 * log α = c by dsimp [c]; ring]
  apply (tendsto_add_atTop_iff_nat 2).mp
  have h0 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop,
      (eventually_ne_atTop 0).mono fun n hn => by simp [hn]⟩
  have hder : HasDerivAt (fun u : ℝ => exp (c * u)) c 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_mul c).exp)
  have hdiff := (hasDerivAt_iff_tendsto_slope_zero.mp hder).comp h0
  have hlim : Tendsto (fun n : ℕ => (1 + (n : ℝ)⁻¹) * ((n : ℝ) * (exp (c * (n : ℝ)⁻¹) - 1)))
      atTop (𝓝 c) := by
    have h1 : Tendsto (fun n : ℕ => 1 + (n : ℝ)⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop (R := ℝ)))
    simpa [Function.comp_def, smul_eq_mul] using h1.mul hdiff
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Nat.add_sub_cancel, fQuantile_two hn hα]
  push_cast
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  simp only [show (n : ℝ) + 2 - 2 = n by ring, c, div_eq_mul_inv]
  field_simp; ring

end ProbabilityTheory.SnedecorF
