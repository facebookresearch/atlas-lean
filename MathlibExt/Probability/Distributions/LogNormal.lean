/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# The log-normal law

`logNormalMeasure μ v` is the law of `exp Y` for `Y ~ N(μ, v)`, defined as the pushforward of
`gaussianReal μ v` along `Real.exp`. The parameters are those of the underlying Gaussian: `μ` is
the mean and `v` the variance of `log X`, not of `X`.

## Main definitions

* `ProbabilityTheory.logNormalPDFReal μ v x`: the density
  `exp (-(log x - μ)² / (2 v)) / (x √(2 π v))` for `x > 0`, and `0` for `x ≤ 0`: the Gaussian
  density of `log x` times the Jacobian `1 / x` of `x ↦ log x`.
* `ProbabilityTheory.logNormalPDF μ v`: `ENNReal.ofReal ∘ logNormalPDFReal μ v`.

## Main results

* `ProbabilityTheory.isProbabilityMeasure_logNormalMeasure`.
* `ProbabilityTheory.logNormalMeasure_Iic_zero`: no mass on `(-∞, 0]`.
* `ProbabilityTheory.logNormalMeasure_real_Iic`: `P(X ≤ t) = P(Y ≤ log t)` for `t > 0`.
* `ProbabilityTheory.logNormalMeasure_real_Ioi`: `P(X > t) = P(Y > log t)` for `t > 0`.
* `ProbabilityTheory.integral_id_logNormalMeasure`: the mean is `exp(μ + v / 2)`, from the
  Gaussian moment generating function at `1`.
* `ProbabilityTheory.logNormalMeasure_eq_withDensity`: for `v ≠ 0` the law has density
  `logNormalPDF μ v` with respect to Lebesgue measure, by the change of variables `x = exp y`.
* `ProbabilityTheory.log_logNormalPDFReal`: for `x > 0`,
  `log f(x) = -(log x - μ)² / (2 v) - log x - log √(2 π v)`; the term `-log x` is the log-Jacobian.
* `ProbabilityTheory.logNormalPDFReal_le_mode`, `ProbabilityTheory.logNormalPDFReal_eq_mode_iff`:
  the density is maximal exactly at its mode `exp (μ - v)`, not at the median `exp μ`.
-/

open MeasureTheory Set Real

open scoped NNReal ENNReal

namespace ProbabilityTheory

@[expose] public section

noncomputable section

/-- **The log-normal law** with log-mean `μ` and log-variance `v`: the pushforward of the
Gaussian `gaussianReal μ v` along `Real.exp`. -/
def logNormalMeasure (μ : ℝ) (v : ℝ≥0) : Measure ℝ :=
  (gaussianReal μ v).map exp

instance isProbabilityMeasure_logNormalMeasure (μ : ℝ) (v : ℝ≥0) :
    IsProbabilityMeasure (logNormalMeasure μ v) :=
  inferInstanceAs (IsProbabilityMeasure ((gaussianReal μ v).map exp))

/-- With zero log-variance the log-normal law is the Dirac mass at `exp μ`. -/
@[simp]
theorem logNormalMeasure_zero_var (μ : ℝ) : logNormalMeasure μ 0 = Measure.dirac (exp μ) := by
  rw [logNormalMeasure, gaussianReal_zero_var, Measure.map_dirac' measurable_exp]

/-- The log-normal law puts no mass on `(-∞, 0]`. -/
theorem logNormalMeasure_Iic_zero (μ : ℝ) (v : ℝ≥0) : logNormalMeasure μ v (Iic 0) = 0 := by
  rw [logNormalMeasure, Measure.map_apply measurable_exp measurableSet_Iic]
  have : exp ⁻¹' Iic 0 = ∅ := eq_empty_of_forall_notMem fun y hy => (exp_pos y).not_ge hy
  simp [this]

/-- **Log-normal CDF**: for `t > 0`, `P(X ≤ t) = P(Y ≤ log t)` with `Y ~ N(μ, v)`. -/
theorem logNormalMeasure_real_Iic (μ : ℝ) (v : ℝ≥0) {t : ℝ} (ht : 0 < t) :
    (logNormalMeasure μ v).real (Iic t) = (gaussianReal μ v).real (Iic (log t)) := by
  rw [logNormalMeasure, map_measureReal_apply measurable_exp measurableSet_Iic]
  congr 1
  ext y
  exact (le_log_iff_exp_le ht).symm

/-- **Log-normal survival function**: for `t > 0`, `P(X > t) = P(Y > log t)` with
`Y ~ N(μ, v)`. -/
theorem logNormalMeasure_real_Ioi (μ : ℝ) (v : ℝ≥0) {t : ℝ} (ht : 0 < t) :
    (logNormalMeasure μ v).real (Ioi t) = (gaussianReal μ v).real (Ioi (log t)) := by
  rw [logNormalMeasure, map_measureReal_apply measurable_exp measurableSet_Ioi]
  congr 1
  ext y
  exact (log_lt_iff_lt_exp ht).symm

/-- **Log-normal mean**: `E[X] = exp(μ + v / 2)`, the Gaussian moment generating function
`mgf_id_gaussianReal` at `1`. -/
theorem integral_id_logNormalMeasure (μ : ℝ) (v : ℝ≥0) :
    ∫ x, x ∂(logNormalMeasure μ v) = exp (μ + v / 2) := by
  rw [logNormalMeasure, integral_map (f := fun x : ℝ => x) measurable_exp.aemeasurable
    aestronglyMeasurable_id]
  have h := congrFun (mgf_id_gaussianReal (μ := μ) (v := v)) 1
  simp only [mgf, id, one_mul, mul_one, one_pow] at h
  exact h

/-! ### The density -/

/-- **The log-normal density** with log-mean `μ` and log-variance `v`: for `x > 0` the Gaussian
density of `log x` divided by `x` (the Jacobian of `x ↦ log x`),
`exp (-(log x - μ)² / (2 v)) / (x √(2 π v))`; it is `0` for `x ≤ 0`, and identically `0` when
`v = 0`, where the law is a Dirac mass (`logNormalMeasure_zero_var`). -/
def logNormalPDFReal (μ : ℝ) (v : ℝ≥0) (x : ℝ) : ℝ :=
  if 0 < x then gaussianPDFReal μ v (log x) / x else 0

/-- The log-normal density with values in `ℝ≥0∞`:
`logNormalPDF μ v x = ENNReal.ofReal (logNormalPDFReal μ v x)`. -/
def logNormalPDF (μ : ℝ) (v : ℝ≥0) (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (logNormalPDFReal μ v x)

theorem logNormalPDFReal_of_pos (μ : ℝ) (v : ℝ≥0) {x : ℝ} (hx : 0 < x) :
    logNormalPDFReal μ v x = gaussianPDFReal μ v (log x) / x := by
  simp only [logNormalPDFReal, hx, ↓reduceIte]

theorem logNormalPDFReal_of_nonpos (μ : ℝ) (v : ℝ≥0) {x : ℝ} (hx : x ≤ 0) :
    logNormalPDFReal μ v x = 0 := by
  simp only [logNormalPDFReal, not_lt.2 hx, ↓reduceIte]

/-- The explicit formula `exp (-(log x - μ)² / (2 v)) / (x √(2 π v))` for `x > 0`. -/
theorem logNormalPDFReal_eq (μ : ℝ) (v : ℝ≥0) {x : ℝ} (hx : 0 < x) :
    logNormalPDFReal μ v x = exp (-(log x - μ) ^ 2 / (2 * v)) / (x * √(2 * π * v)) := by
  rw [logNormalPDFReal_of_pos μ v hx, gaussianPDFReal]
  field_simp

theorem logNormalPDFReal_nonneg (μ : ℝ) (v : ℝ≥0) (x : ℝ) : 0 ≤ logNormalPDFReal μ v x := by
  unfold logNormalPDFReal
  split_ifs with hx
  · exact div_nonneg (gaussianPDFReal_nonneg μ v _) hx.le
  · exact le_rfl

theorem logNormalPDFReal_pos (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {x : ℝ} (hx : 0 < x) :
    0 < logNormalPDFReal μ v x := by
  rw [logNormalPDFReal_of_pos μ v hx]
  exact div_pos (gaussianPDFReal_pos μ v _ hv) hx

theorem measurable_logNormalPDFReal (μ : ℝ) (v : ℝ≥0) : Measurable (logNormalPDFReal μ v) := by
  unfold logNormalPDFReal
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  exact ((measurable_gaussianPDFReal μ v).comp measurable_log).div measurable_id

theorem measurable_logNormalPDF (μ : ℝ) (v : ℝ≥0) : Measurable (logNormalPDF μ v) :=
  (measurable_logNormalPDFReal μ v).ennreal_ofReal

/-- **The log-normal law has density `logNormalPDF μ v` with respect to Lebesgue measure**
(`volume` on `ℝ`) for `v ≠ 0`. The pushforward of
`N(μ, v)` along `exp` is computed by the change of variables `x = exp y`, whose Jacobian
`exp y` cancels the factor `1 / x` of the density. -/
theorem logNormalMeasure_eq_withDensity (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    logNormalMeasure μ v = volume.withDensity (logNormalPDF μ v) := by
  ext s hs
  have hpre : MeasurableSet (exp ⁻¹' s) := measurable_exp hs
  rw [logNormalMeasure, Measure.map_apply measurable_exp hs, gaussianReal_of_var_ne_zero μ hv,
    withDensity_apply _ hpre, withDensity_apply _ hs]
  have himage : exp '' (exp ⁻¹' s) = s ∩ Ioi 0 := by
    rw [image_preimage_eq_inter_range, range_exp]
  have hcov := lintegral_image_eq_lintegral_abs_deriv_mul hpre
    (fun y _ => (hasDerivAt_exp y).hasDerivWithinAt) exp_injective.injOn (logNormalPDF μ v)
  rw [himage] at hcov
  have hzero : ∫⁻ x in s \ Ioi 0, logNormalPDF μ v x = 0 := by
    rw [setLIntegral_congr_fun (hs.diff measurableSet_Ioi) (g := fun _ => 0)
      (fun x hx => by simp [logNormalPDF, logNormalPDFReal_of_nonpos μ v (not_lt.1 hx.2)])]
    simp
  have hsplit : ∫⁻ x in s, logNormalPDF μ v x = ∫⁻ x in s ∩ Ioi 0, logNormalPDF μ v x := by
    rw [← lintegral_inter_add_sdiff (μ := volume) (logNormalPDF μ v) s measurableSet_Ioi, hzero,
      add_zero]
  rw [hsplit, hcov]
  refine setLIntegral_congr_fun hpre (fun y _ => ?_)
  rw [abs_of_pos (exp_pos y), logNormalPDF, logNormalPDFReal_of_pos μ v (exp_pos y), log_exp,
    gaussianPDF, ← ENNReal.ofReal_mul (exp_pos y).le, mul_div_cancel₀ _ (exp_pos y).ne']

/-- For `v ≠ 0` the log-normal density integrates to one against Lebesgue measure. The hypothesis
is needed: at `v = 0` the density is identically `0`, so its integral is `0`. -/
theorem lintegral_logNormalPDF_eq_one (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ∫⁻ x, logNormalPDF μ v x = 1 := by
  have h := measure_univ (μ := logNormalMeasure μ v)
  rwa [logNormalMeasure_eq_withDensity μ hv, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] at h

/-- **Log-density on the original scale.** For `v ≠ 0` and `x > 0`,
`log f(x) = -(log x - μ)² / (2 v) - log x - log √(2 π v)`. The term `-log x` is the log-Jacobian
of `x ↦ log x`; it is absent from the Gaussian log-density of `log x`. -/
theorem log_logNormalPDFReal (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {x : ℝ} (hx : 0 < x) :
    log (logNormalPDFReal μ v x) = -(log x - μ) ^ 2 / (2 * v) - log x - log √(2 * π * v) := by
  have hv' : (0 : ℝ) < v := lt_of_le_of_ne v.2 (Ne.symm (by exact_mod_cast hv))
  have hs : 0 < √(2 * π * v) := Real.sqrt_pos.2 (by positivity)
  rw [logNormalPDFReal_eq μ v hx, log_div (exp_pos _).ne' (mul_pos hx hs).ne',
    log_mul hx.ne' hs.ne', log_exp]
  ring

/-- Completing the square: `-(u - μ)² / (2 v) - u = -(u - (μ - v))² / (2 v) + v / 2 - μ`. -/
private lemma logPenalty_eq (μ u : ℝ) {v : ℝ} (hv : 0 < v) :
    -(u - μ) ^ 2 / (2 * v) - u = -((u - (μ - v)) ^ 2 / (2 * v)) + v / 2 - μ := by
  field_simp
  ring

/-- **Mode of the log-normal density.** For `v ≠ 0` the density is maximal at `exp (μ - v)`:
`f(x) ≤ f(exp (μ - v))` for every `x`. The mode lies below the median `exp μ`; the shift `-v` comes
from the log-Jacobian term of `log_logNormalPDFReal`. -/
theorem logNormalPDFReal_le_mode (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    logNormalPDFReal μ v x ≤ logNormalPDFReal μ v (exp (μ - v)) := by
  have hv' : (0 : ℝ) < v := lt_of_le_of_ne v.2 (Ne.symm (by exact_mod_cast hv))
  rcases le_or_gt x 0 with hx | hx
  · rw [logNormalPDFReal_of_nonpos μ v hx]
    exact logNormalPDFReal_nonneg μ v _
  · rw [← log_le_log_iff (logNormalPDFReal_pos μ hv hx) (logNormalPDFReal_pos μ hv (exp_pos _)),
      log_logNormalPDFReal μ hv hx, log_logNormalPDFReal μ hv (exp_pos _), log_exp]
    have h1 := logPenalty_eq μ (log x) hv'
    have h2 : -(μ - v - μ) ^ 2 / (2 * v) - (μ - v) = v / 2 - μ := by
      field_simp
      ring
    have : 0 ≤ (log x - (μ - v)) ^ 2 / (2 * v) := by positivity
    linarith

/-- **The mode is the unique maximizer.** For `v ≠ 0` and any real `x`,
`f(x) = f(exp (μ - v))` only at `x = exp (μ - v)`; for `x ≤ 0` both sides fail, as `f(x) = 0`. -/
theorem logNormalPDFReal_eq_mode_iff (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {x : ℝ} :
    logNormalPDFReal μ v x = logNormalPDFReal μ v (exp (μ - v)) ↔ x = exp (μ - v) := by
  have hv' : (0 : ℝ) < v := lt_of_le_of_ne v.2 (Ne.symm (by exact_mod_cast hv))
  rcases le_or_gt x 0 with hx | hx
  · rw [logNormalPDFReal_of_nonpos μ v hx]
    constructor
    · intro h
      exact absurd h.symm (logNormalPDFReal_pos μ hv (exp_pos _)).ne'
    · intro h
      have : 0 < x := by rw [h]; exact exp_pos _
      exact absurd this hx.not_gt
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have h' := congrArg log h
  rw [log_logNormalPDFReal μ hv hx, log_logNormalPDFReal μ hv (exp_pos _), log_exp] at h'
  have h1 := logPenalty_eq μ (log x) hv'
  have h2 : -(μ - v - μ) ^ 2 / (2 * v) - (μ - v) = v / 2 - μ := by
    field_simp
    ring
  have hsq : (log x - (μ - v)) ^ 2 / (2 * v) = 0 := by linarith
  have : log x = μ - v := by
    have := (div_eq_zero_iff.1 hsq).resolve_right (by positivity)
    nlinarith [pow_eq_zero_iff (n := 2) (two_ne_zero) |>.1 this]
  rw [← this, exp_log hx]

end

end

end ProbabilityTheory
