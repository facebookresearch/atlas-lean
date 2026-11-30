/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import MathlibExt.Probability.Distributions.ExponentialMemoryless
import MathlibExt.Probability.Distributions.ExponentialMoments

/-!
# Equilibrium residual service measures

The normalized strict tail defines a measure for any measure on the reals. If the original
measure gives no mass to negative values and has positive finite first moment, its residual
measure has mass one and has the moment formula of Adan and Resing in extended nonnegative reals.
The residual measure of an exponential law of positive rate is that same exponential law.

## References

- Ivo Adan and Jacques Resing, *Queueing Systems*, lecture notes, Eindhoven University of
  Technology, 26 March 2015, §7.7, p. 71 (residual density and moments) and §2.4.3, p. 13
  (exponential density and distribution function). https://www.win.tue.nl/~iadan/queueing.pdf
-/

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

/-- **Equilibrium residual measure.** For a measure `μ` on the reals, use the density
`μ (Ioi t)` divided by the nonnegative integral of `ENNReal.ofReal` against `μ`, with
respect to Lebesgue measure restricted to `[0, ∞)`. Division is in `ℝ≥0∞`; this definition
makes no normalization assumption on `μ`. This is the measure construction behind the
residual density in Adan and Resing, *Queueing Systems*, §7.7, p. 71. -/
public noncomputable def equilibriumResidualMeasure (μ : Measure ℝ) : Measure ℝ :=
  (volume.restrict (Ici 0)).withDensity (fun t ↦ μ (Ioi t) / (∫⁻ x, ENNReal.ofReal x ∂μ))

/-- **Density of the equilibrium residual measure.** For any measure `μ` on the reals,
`equilibriumResidualMeasure μ` is the density change on `[0, ∞)` by the strict tail divided
by the nonnegative first moment, in `ℝ≥0∞` (Adan and Resing, *Queueing Systems*, §7.7, p. 71). -/
public theorem equilibriumResidualMeasure_eq_withDensity (μ : Measure ℝ) :
    equilibriumResidualMeasure μ =
      (volume.restrict (Ici 0)).withDensity (fun t ↦ μ (Ioi t) / (∫⁻ x, ENNReal.ofReal x ∂μ)) := by
  unfold equilibriumResidualMeasure
  rfl

private theorem ae_nonneg_of_measure_Iio_eq_zero {μ : Measure ℝ} (hμ : μ (Iio 0) = 0) :
    ∀ᵐ x ∂μ, 0 ≤ x := by
  rwa [ae_iff, show {x : ℝ | ¬ 0 ≤ x} = Iio 0 by ext; simp]

private theorem measurable_strictTail (μ : Measure ℝ) : Measurable (fun t : ℝ ↦ μ (Ioi t)) :=
  Antitone.measurable fun _ _ h ↦ measure_mono (Ioi_subset_Ioi h)

/-- **Integral of the strict tail.** For a real measure giving no mass to `(-∞, 0)`,
the integral of its strict tail over `[0, ∞)` equals its first moment in `ℝ≥0∞`,
including when infinite. This is the layer-cake normalization of the residual density
in Adan and Resing, *Queueing Systems*, §7.7, p. 71. -/
public theorem lintegral_strictTail_Ici_eq {μ : Measure ℝ} (hμ : μ (Iio 0) = 0) :
    (∫⁻ t in Ici 0, μ (Ioi t)) = ∫⁻ x, ENNReal.ofReal x ∂μ := by
  rw [← restrict_Ioi_eq_restrict_Ici]
  exact (lintegral_eq_lintegral_meas_lt μ (ae_nonneg_of_measure_Iio_eq_zero hμ)
    measurable_id.aemeasurable).symm

/-- **Mass of the equilibrium residual measure.** If a real measure `μ` gives no mass to
`(-∞, 0)` and its first moment in `ℝ≥0∞` is positive and finite, then the total mass of
`equilibriumResidualMeasure μ` is one. This normalizes the density of Adan and Resing,
*Queueing Systems*, §7.7, p. 71; `μ` itself need not be normalized. -/
public theorem equilibriumResidualMeasure_univ {μ : Measure ℝ} (hμ : μ (Iio 0) = 0)
    (hm₀ : 0 < ∫⁻ x, ENNReal.ofReal x ∂μ) (hm₁ : (∫⁻ x, ENNReal.ofReal x ∂μ) < ∞) :
    equilibriumResidualMeasure μ univ = 1 := by
  rw [equilibriumResidualMeasure_eq_withDensity, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  simp only [div_eq_mul_inv]
  rw [lintegral_mul_const _ (measurable_strictTail μ), lintegral_strictTail_Ici_eq hμ,
    ENNReal.mul_inv_cancel hm₀.ne' hm₁.ne]

/-- **Moments of the equilibrium residual measure.** If a real measure `μ` gives no mass to
`(-∞, 0)` and has positive finite first moment `m`, then for each natural `n` the `n`-th
moment of its residual measure equals the `(n + 1)`-st moment of `μ` divided by `(n + 1)m`.
All moments are nonnegative integrals in `ℝ≥0∞`, so the higher moment may be infinite;
normalization of `μ` is not needed. This is the moment formula of Adan and Resing,
*Queueing Systems*, §7.7, p. 71, in measure form. -/
public theorem lintegral_pow_equilibriumResidualMeasure {μ : Measure ℝ} (hμ : μ (Iio 0) = 0)
    (hm₀ : 0 < ∫⁻ x, ENNReal.ofReal x ∂μ) (hm₁ : (∫⁻ x, ENNReal.ofReal x ∂μ) < ∞) (n : ℕ) :
    (∫⁻ t, ENNReal.ofReal (t ^ n) ∂equilibriumResidualMeasure μ) =
      (∫⁻ x, ENNReal.ofReal (x ^ (n + 1)) ∂μ) /
        ((↑(n + 1) : ℝ≥0∞) * (∫⁻ x, ENNReal.ofReal x ∂μ)) := by
  have hpow : Measurable (fun t : ℝ ↦ ENNReal.ofReal (t ^ n)) := by fun_prop
  have hweighted := lintegral_comp_eq_lintegral_meas_lt_mul μ
    (ae_nonneg_of_measure_Iio_eq_zero hμ) measurable_id.aemeasurable
    (g := fun t ↦ t ^ n) (fun t _ ↦ (continuous_pow n).intervalIntegrable 0 t)
    ((ae_restrict_iff' measurableSet_Ioi).mpr <|
      Filter.Eventually.of_forall fun t ht ↦ pow_nonneg (le_of_lt ht) n)
  have hmoment : (∫⁻ t in Ici 0, μ (Ioi t) * ENNReal.ofReal (t ^ n)) =
      (∫⁻ x, ENNReal.ofReal (x ^ (n + 1)) ∂μ) / (↑(n + 1) : ℝ≥0∞) := by
    rw [← restrict_Ioi_eq_restrict_Ici]
    trans ∫⁻ x, ENNReal.ofReal (∫ t in 0..x, t ^ n) ∂μ
    · exact hweighted.symm
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hcast : ENNReal.ofReal ((n : ℝ) + 1) = (↑(n + 1) : ℝ≥0∞) := by
      rw [← Nat.cast_succ, ENNReal.ofReal_natCast]
    simp only [integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero,
      ENNReal.ofReal_div_of_pos hpos, hcast]
    simp only [div_eq_mul_inv]
    exact lintegral_mul_const _ (f := fun x : ℝ ↦ ENNReal.ofReal (x ^ (n + 1))) (by fun_prop)
  rw [equilibriumResidualMeasure_eq_withDensity,
    lintegral_withDensity_eq_lintegral_mul _ ((measurable_strictTail μ).div_const _) hpow]
  simp only [Pi.mul_apply, div_eq_mul_inv]
  simp_rw [mul_right_comm (μ (Ioi _)) (∫⁻ x, ENNReal.ofReal x ∂μ)⁻¹]
  rw [lintegral_mul_const _ ((measurable_strictTail μ).fun_mul hpow), hmoment, div_eq_mul_inv,
    mul_assoc, ENNReal.mul_inv (Or.inr hm₁.ne) (Or.inr hm₀.ne')]

/-- **Exponential fixed point of the equilibrium residual measure.** For a real rate `r > 0`,
the equilibrium residual measure of `expMeasure r` equals `expMeasure r`. This specializes
the residual density of Adan and Resing, *Queueing Systems*, §7.7, p. 71, using the
exponential formulas in §2.4.3, p. 13. -/
public theorem equilibriumResidualMeasure_expMeasure {r : ℝ} (hr : 0 < r) :
    equilibriumResidualMeasure (expMeasure r) = expMeasure r := by
  let _ := isProbabilityMeasure_expMeasure hr
  have hae : ∀ᵐ x ∂expMeasure r, 0 ≤ x := ae_nonneg_gammaMeasure 1 r
  have hm : (∫⁻ x, ENNReal.ofReal x ∂expMeasure r) = ENNReal.ofReal r⁻¹ := by
    have hi : Integrable (fun x : ℝ ↦ x) (expMeasure r) := integrable_id_expMeasure hr
    rw [← ofReal_integral_eq_lintegral_ofReal hi hae, integral_id_expMeasure hr]
  rw [equilibriumResidualMeasure_eq_withDensity, hm, ← withDensity_indicator measurableSet_Ici,
    expMeasure, gammaMeasure]
  apply withDensity_congr_ae
  refine Filter.Eventually.of_forall fun t ↦ ?_
  change (Ici (0 : ℝ)).indicator (fun x ↦ expMeasure r (Ioi x) / ENNReal.ofReal r⁻¹) t =
    exponentialPDF r t
  by_cases ht : 0 ≤ t
  · rw [indicator_of_mem ht, ← ENNReal.ofReal_toReal (measure_ne_top (expMeasure r) (Ioi t)),
      ← measureReal_def, survival_eq_one_sub_cdf, cdf_expMeasure_eq hr, ite_eq_left ht,
      sub_sub_cancel, exponentialPDF_of_nonneg ht, ← ENNReal.ofReal_div_of_pos (inv_pos.mpr hr),
      div_inv_eq_mul, mul_comm]
  · rw [indicator_of_notMem (show t ∉ Ici (0 : ℝ) from ht),
      exponentialPDF_of_neg (lt_of_not_ge ht)]

end ProbabilityTheory
