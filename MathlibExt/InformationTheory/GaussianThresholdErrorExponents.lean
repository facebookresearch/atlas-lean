/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.Experiment.Power
import MathlibExt.Probability.Distributions.GaussianTail
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Error exponents of sample-mean threshold tests for a Gaussian shift
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators Topology ENNReal NNReal
open MathlibExt.Probability.Statistics.Experiment

namespace InformationTheory

private abbrev normalTail (t : ℝ) : ℝ :=
  (gaussianReal 0 1).real (Ioi t)

private def normalFactor : ℝ := (Real.sqrt (2 * Real.pi))⁻¹

private lemma normalFactor_pos : 0 < normalFactor := by
  unfold normalFactor
  positivity

-- A unit interval suffices for the logarithmic rate; no Mills-ratio limit is needed.
private lemma interval_le_normalTail {t : ℝ} (ht : 0 ≤ t) :
    normalFactor * Real.exp (-((t + 1) ^ 2) / 2) ≤ normalTail t := by
  let c := normalFactor * Real.exp (-((t + 1) ^ 2) / 2)
  have hab : t ≤ t + 1 := by linarith
  have hcont : Continuous (gaussianPDFReal 0 1) := by
    unfold gaussianPDFReal
    fun_prop
  have hpoint (y : ℝ) (hy : y ∈ Icc t (t + 1)) :
      c ≤ gaussianPDFReal 0 1 y := by
    have hy0 : 0 ≤ y := ht.trans hy.1
    have hs : y ^ 2 ≤ (t + 1) ^ 2 := by
      have hprod := mul_nonneg (sub_nonneg.mpr hy.2)
        (show 0 ≤ t + 1 + y by linarith)
      nlinarith only [hprod]
    change normalFactor * Real.exp (-((t + 1) ^ 2) / 2) ≤ _
    rw [gaussianPDFReal]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    apply mul_le_mul_of_nonneg_left _ normalFactor_pos.le
    apply Real.exp_le_exp.mpr
    linarith
  change c ≤ normalTail t
  calc
    c = ∫ _y in t..(t + 1), c := by
      simp [intervalIntegral.integral_const]
    _ ≤ ∫ y in t..(t + 1), gaussianPDFReal 0 1 y :=
      intervalIntegral.integral_mono_on hab (continuous_const.intervalIntegrable _ _)
        (hcont.intervalIntegrable _ _) hpoint
    _ = (gaussianReal 0 1).real (Ioc t (t + 1)) := by
      rw [intervalIntegral.integral_of_le hab, measureReal_def,
        gaussianReal_apply_eq_integral 0 one_ne_zero,
        ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc
          fun y _ => gaussianPDFReal_nonneg _ _ y)]
    _ ≤ normalTail t :=
      measureReal_mono (fun _ hy => hy.1)

private lemma normalTail_log_bounds {t : ℝ} (ht : 0 ≤ t) :
    t ^ 2 / 2 ≤ -Real.log (normalTail t) ∧
      -Real.log (normalTail t) ≤ (t + 1) ^ 2 / 2 - Real.log normalFactor := by
  have hlo := interval_le_normalTail ht
  have hlpos : 0 < normalFactor * Real.exp (-((t + 1) ^ 2) / 2) :=
    mul_pos normalFactor_pos (Real.exp_pos _)
  have htpos : 0 < normalTail t := lt_of_lt_of_le hlpos hlo
  have hu := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (gaussianReal_Ioi_le_half_exp ht)
  have hu' : normalTail t ≤ Real.exp (-(t ^ 2) / 2) / 2 := by
    rw [ENNReal.toReal_ofReal (by positivity)] at hu
    exact hu
  have hu'' : normalTail t ≤ Real.exp (-(t ^ 2) / 2) := by
    linarith [Real.exp_pos (-(t ^ 2) / 2)]
  have hlogU := Real.log_le_log htpos hu''
  have hlogL := Real.log_le_log hlpos hlo
  rw [Real.log_exp] at hlogU
  rw [Real.log_mul normalFactor_pos.ne' (Real.exp_pos _).ne',
    Real.log_exp] at hlogL
  constructor <;> linarith

private lemma normalTail_scaled_rate (a : ℝ) (ha : 0 ≤ a) :
    Tendsto (fun n : ℕ =>
      -Real.log (normalTail (Real.sqrt (n : ℝ) * a)) / (n : ℝ))
      atTop (𝓝 (a ^ 2 / 2)) := by
  let upper (n : ℕ) : ℝ :=
    (a + (Real.sqrt (n : ℝ))⁻¹) ^ 2 / 2 - Real.log normalFactor / (n : ℝ)
  have hi : Tendsto (fun n : ℕ => (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hc : Tendsto (fun n : ℕ => Real.log normalFactor / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop _
  have ha' : Tendsto (fun _ : ℕ => a) atTop (𝓝 a) := tendsto_const_nhds
  have hupper : Tendsto upper atTop (𝓝 (a ^ 2 / 2)) := by
    simpa [upper] using ((((ha'.add hi).pow 2).div_const 2).sub hc)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (f := fun n : ℕ => -Real.log (normalTail (Real.sqrt (n : ℝ) * a)) / (n : ℝ))
    (g := fun _ : ℕ => a ^ 2 / 2) (h := upper) tendsto_const_nhds hupper
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
    have hb := (normalTail_log_bounds (mul_nonneg (Real.sqrt_nonneg (n : ℝ)) ha)).1
    calc
      a ^ 2 / 2 = (Real.sqrt (n : ℝ) * a) ^ 2 / 2 / (n : ℝ) := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
        field_simp [hnR.ne']
      _ ≤ _ := div_le_div_of_nonneg_right hb hnR.le
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
    let s := Real.sqrt (n : ℝ)
    have hs : s ≠ 0 := (Real.sqrt_pos.mpr hnR).ne'
    have hsq : (n : ℝ) = s ^ 2 := (Real.sq_sqrt hnR.le).symm
    have hb := (normalTail_log_bounds (mul_nonneg (Real.sqrt_nonneg (n : ℝ)) ha)).2
    calc
      -Real.log (normalTail (Real.sqrt (n : ℝ) * a)) / (n : ℝ)
          ≤ ((s * a + 1) ^ 2 / 2 - Real.log normalFactor) / (n : ℝ) :=
        div_le_div_of_nonneg_right hb hnR.le
      _ = upper n := by
        change ((s * a + 1) ^ 2 / 2 - Real.log normalFactor) / (n : ℝ) =
          (a + s⁻¹) ^ 2 / 2 - Real.log normalFactor / (n : ℝ)
        rw [hsq]
        field_simp [hs]

/-- **Attained error exponents for a Gaussian sample-mean threshold test.**

For independent observations of variance one, test mean zero against mean $\mu$ by
rejecting when the sample mean exceeds $a$, where $0\le a\le\mu$. At positive sample
size $n$, the two errors are the standard normal upper tails at $\sqrt n\,a$ and
$\sqrt n\,(\mu-a)$. Their negative natural logarithms divided by $n$ converge to
$a^2/2$ and $(\mu-a)^2/2$, respectively.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part III, Exercise III.19(b,c), pp. 333–334, asks for the optimal
error-exponent curve and the Chernoff exponent for a normal mean shift. The threshold tests,
finite-sample probabilities and attained exponents in nats are proved here, without an
optimality claim over all tests. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
theorem gaussian_threshold_error_exponents (μ a : ℝ) (ha : 0 ≤ a) (haμ : a ≤ μ) :
    let P := fun (n : ℕ) (m : ℝ) =>
      Measure.pi fun _ : Fin n => gaussianReal m 1
    let R := fun n : ℕ => {x : Fin n → ℝ | a < (∑ i, x i) / (n : ℝ)}
    let T := fun t : ℝ => (gaussianReal 0 1).real (Ioi t)
    (∀ n : ℕ, 0 < n →
      (P n 0).real (R n) = T (Real.sqrt (n : ℝ) * a) ∧
      (P n μ).real (R n)ᶜ = T (Real.sqrt (n : ℝ) * (μ - a))) ∧
    Tendsto (fun n : ℕ => -Real.log ((P n 0).real (R n)) / (n : ℝ))
      atTop (𝓝 (a ^ 2 / 2)) ∧
    Tendsto (fun n : ℕ => -Real.log ((P n μ).real (R n)ᶜ) / (n : ℝ))
      atTop (𝓝 ((μ - a) ^ 2 / 2)) := by
  intro P R T
  have tail_cdf (t : ℝ) : T t = 1 - cdf (gaussianReal 0 1) t := by
    change (gaussianReal 0 1).real (Ioi t) = _
    rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, cdf_eq_real]
  have finiteErrors (n : ℕ) (hn : 0 < n) :
      (P n 0).real (R n) = T (Real.sqrt (n : ℝ) * a) ∧
      (P n μ).real (R n)ᶜ = T (Real.sqrt (n : ℝ) * (μ - a)) := by
    have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
    have hm : MeasurableSet (R n) := by
      change MeasurableSet {x : Fin n → ℝ | a < (∑ i, x i) / (n : ℝ)}
      exact measurableSet_lt measurable_const (by fun_prop)
    have hR : R n = zTestReject n 0 1 (Real.sqrt (n : ℝ) * a) := by
      ext x
      change (a < (∑ i, x i) / (n : ℝ)) ↔
        Real.sqrt (n : ℝ) * a < zStat n 0 1 x
      simp only [zStat, sub_zero, NNReal.coe_one, Real.sqrt_one, div_one]
      constructor
      · exact fun h => mul_lt_mul_of_pos_left h hs
      · intro h
        by_contra! h'
        exact (not_lt_of_ge (mul_le_mul_of_nonneg_left h' hs.le)) h
    constructor
    · rw [hR, tail_cdf]
      simpa [P] using measureReal_zTestReject hn 0 0
        (Real.sqrt (n : ℝ) * a) (v := 1) one_ne_zero
    · rw [probReal_compl_eq_one_sub hm, hR, tail_cdf]
      have hp : (P n μ).real (zTestReject n 0 1 (Real.sqrt (n : ℝ) * a)) =
          cdf (gaussianReal 0 1) (Real.sqrt (n : ℝ) * (μ - a)) := by
        simpa [P, mul_sub] using measureReal_zTestReject_eq_cdf hn 0 μ
          (Real.sqrt (n : ℝ) * a) (v := 1) one_ne_zero
      rw [hp]
  refine ⟨finiteErrors, ?_, ?_⟩
  · apply (normalTail_scaled_rate a ha).congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    rw [(finiteErrors n hn).1]
  · apply (normalTail_scaled_rate (μ - a) (sub_nonneg.mpr haμ)).congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    rw [(finiteErrors n hn).2]

end InformationTheory
