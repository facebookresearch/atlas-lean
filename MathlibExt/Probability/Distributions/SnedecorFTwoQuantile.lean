/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Distributions.SnedecorF
public import MathlibExt.Probability.Quantile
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
    cdf (snedecorFMeasure 2 k) x = 1 - (1 + 2*x/k) ^ (-(k:ℝ)/2) := by
  haveI := isProbabilityMeasure_snedecorFMeasure (show 0 < 2 by decide) hk
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  let g : ℝ → ℝ := fun t => (1 + 2*t/k) ^ (-(k:ℝ)/2 - 1)
  have hn (t : ℝ) (ht : 0 ≤ t) : 0 < 1 + 2*t/k := by positivity
  have hc : ContinuousOn g (Icc 0 x) := by
    intro t ht
    unfold g; fun_prop (disch := first | exact (hn t ht.1).ne' | positivity)
  have hInt := hc.intervalIntegrable_of_Icc hx (μ := volume)
  have hpos : 0 ≤ᵐ[volume.restrict (Ioc 0 x)] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact Real.rpow_nonneg (hn t ht.1.le).le _
  have hpdf : snedecorFMeasure 2 k = volume.withDensity
      (fun t => (Ioi (0:ℝ)).indicator (fun u => ENNReal.ofReal (g u)) t) := by
    unfold snedecorFMeasure
    congr 1; funext t; by_cases ht : 0 < t
    · rw [Set.indicator_of_mem ht]; simp only [ht, ↓reduceIte, Nat.cast_ofNat]
      congr 1
      have hG := Real.Gamma_add_one (show (k:ℝ)/2 ≠ 0 by positivity)
      rw [show ((2:ℝ)+k)/2 = (k:ℝ)/2+1 by ring, hG]
      norm_num [g, show -((2:ℝ)+k)/2 = -(k:ℝ)/2-1 by ring]
      field_simp [ne_of_gt (Real.Gamma_pos_of_pos (show 0 < (k:ℝ)/2 by positivity))]
      congr 1 <;> ring
    · simp [ht, Set.indicator_of_notMem (show t ∉ Ioi (0:ℝ) from ht)]
  rw [cdf_eq_real, measureReal_def, hpdf, withDensity_apply _ measurableSet_Iic,
    lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
    show Ioi (0:ℝ) ∩ Iic x = Ioc 0 x from rfl,
    ← ofReal_integral_eq_lintegral_ofReal ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx).1 hInt) hpos,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hpos), ← intervalIntegral.integral_of_le hx]
  let H := fun t : ℝ => 1 - (1+2*t/k)^(-(k:ℝ)/2)
  have hder (t : ℝ) (ht : t ∈ [[(0:ℝ),x]]) : HasDerivAt H (g t) t := by
    have ht' : 0 ≤ t := (uIcc_of_le hx ▸ ht).1
    have h1 : HasDerivAt (fun s : ℝ => 1+2*s/k) (2/k) t := by
      convert ((((hasDerivAt_id t).const_mul 2).div_const k).const_add 1) using 1 <;> norm_num
    convert (h1.rpow_const (p := -(k:ℝ)/2) (Or.inl (hn t ht').ne')).const_sub (1:ℝ) using 1
    dsimp [g]; field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hInt]; simp [H]

/-- The upper `α` critical value of `F(2,k)` is `k/2 (exp(−2 log(α)/k)−1)`.
Hypothesis: the denominator degree of freedom `k` is positive.
Hypothesis: the real tail probability `α` is strictly between zero and one.
Sources: Casella and Berger, *Statistical Inference*, 2nd ed., Definition 5.3.6; inversion
of the two-degree cumulative distribution is derived here. -/
theorem fQuantile_two {k : ℕ} (hk : 0 < k) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) :
    cdfQuantile (snedecorFMeasure 2 k) (1-α) = k/2 * (exp (-(2*log α)/k) - 1) := by
  let μ := snedecorFMeasure 2 k
  haveI : IsProbabilityMeasure μ := isProbabilityMeasure_snedecorFMeasure (by decide) hk
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hα' := log_neg hα.1 hα.2
  let t := (k:ℝ)/2 * (exp (-(2*log α)/k)-1)
  have he : 1 < exp (-(2*log α)/k) := one_lt_exp_iff.mpr (div_pos (by linarith) hk')
  have ht : 0 < t := mul_pos (by positivity) (by linarith)
  have hu : 1-α ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hα.2],by linarith [hα.1]⟩
  have hlevel : cdf μ t = 1-α := by
    rw [two_df_cdf hk ht.le]
    have hb : 1+2*t/k = exp (-(2*log α)/k) := by dsimp [t]; field_simp; ring
    rw [hb, ← exp_mul, show -(2*log α)/k * (-(k:ℝ)/2) = log α by field_simp, exp_log hα.1]
  apply le_antisymm ((cdfQuantile_le_iff μ hu).2 hlevel.ge)
  by_contra! h
  let q := cdfQuantile μ (1-α)
  have hq : 0 < q := by
    by_contra! hn
    have h0 := (monotone_cdf μ hn).trans_eq (two_df_cdf hk (le_refl 0))
    simp at h0
    linarith [cdfQuantile_mem μ hu, hu.1]
  have hstrict : cdf μ q < cdf μ t := by
    rw [two_df_cdf hk hq.le, two_df_cdf hk ht.le]
    apply sub_lt_sub_left
    apply Real.rpow_lt_rpow_of_neg (by positivity) _ (by linarith)
    linarith [(div_lt_div_iff_of_pos_right hk').2 (show 2*q<2*t by linarith)]
  linarith [cdfQuantile_mem μ hu]

end ProbabilityTheory.SnedecorF
