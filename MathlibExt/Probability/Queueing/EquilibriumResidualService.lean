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
import MathlibExt.Probability.Distributions.ExponentialMoments

/-!
# Equilibrium residual service time

For a probability law supported on the nonnegative reals with positive finite mean, the
normalized strict survival function is a probability density on the nonnegative half-line.
Its nonnegative integer moments are given by the next service moment, divided by the mean
and the new moment order, even when the numerator is infinite. A positive-rate exponential
law is fixed by this construction. No renewal-process interpretation is asserted.

## References

- Ivo Adan and Jacques Resing, *Queueing Systems*, lecture notes, Eindhoven University of
  Technology, 26 March 2015, §7.7, p. 71, the displays for $f_R(t)$ and $E(R^n)$;
  §2.4.3, pp. 13–14, for the exponential distribution.
  https://www.win.tue.nl/~iadan/queueing.pdf
-/

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

private theorem ofReal_one_sub_cdf_eq_tail (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) :
    ENNReal.ofReal (1 - cdf μ t) = μ (Ioi t) := by
  rw [cdf_eq_real, ← probReal_univ (μ := μ), ← measureReal_compl measurableSet_Iic, compl_Iic,
    Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ _)]

private theorem residual_eq_expMeasure {r : ℝ} (hr : 0 < r) :
    (volume.restrict (Ici 0)).withDensity
      (fun t ↦ expMeasure r (Ioi t) / (∫⁻ x, ENNReal.ofReal x ∂expMeasure r)) = expMeasure r := by
  let _ := isProbabilityMeasure_expMeasure hr
  have hae : ∀ᵐ x ∂expMeasure r, 0 ≤ x := by
    simp only [ae_iff, not_le]
    change expMeasure r (Iio 0) = 0
    rw [expMeasure, gammaMeasure, withDensity_apply _ measurableSet_Iio]
    exact lintegral_exponentialPDF_of_nonpos le_rfl
  have hm : (∫⁻ x, ENNReal.ofReal x ∂expMeasure r) = ENNReal.ofReal r⁻¹ := by
    have hi : Integrable (fun x : ℝ ↦ x) (expMeasure r) := integrable_id_expMeasure hr
    rw [← ofReal_integral_eq_lintegral_ofReal hi hae, integral_id_expMeasure hr]
  rw [hm, ← withDensity_indicator measurableSet_Ici, expMeasure, gammaMeasure]
  apply withDensity_congr_ae
  refine Filter.Eventually.of_forall fun t ↦ ?_
  change (Ici (0 : ℝ)).indicator (fun x ↦ expMeasure r (Ioi x) / ENNReal.ofReal r⁻¹) t =
    exponentialPDF r t
  by_cases ht : 0 ≤ t
  · rw [indicator_of_mem ht, ← ofReal_one_sub_cdf_eq_tail, cdf_expMeasure_eq hr, ite_eq_left ht,
      sub_sub_cancel, exponentialPDF_of_nonneg ht, ← ENNReal.ofReal_div_of_pos (inv_pos.mpr hr),
      div_inv_eq_mul, mul_comm]
  · rw [indicator_of_notMem (show t ∉ Ici (0 : ℝ) from ht),
      exponentialPDF_of_neg (lt_of_not_ge ht)]

/-- **Equilibrium residual service time.** For a probability law `μ` on the reals, let `m`
be the nonnegative integral of $x \mapsto \max(x,0)$ against `μ`, and let `ρ` be the law
candidate with density $\mu((t,\infty))/m$ on $[0,\infty)$ and zero elsewhere, with division
in the extended nonnegative reals. The strict tail is $1-F_\mu(t)$, even at atoms.

If `μ` gives no mass to negative values and $0<m<\infty$, the unnormalized tail integrates
on $[0,\infty)$ to `m`, `ρ` is a probability measure, and its $n$-th moment for every natural
$n$ is $\int x^{n+1}\,d\mu(x)/((n+1)m)$. Moments are nonnegative integrals, including the
value $\infty$. If `μ` is exponential of positive rate, `ρ = μ`.

Source: Ivo Adan and Jacques Resing, *Queueing Systems*, §7.7, p. 71 (density and moments)
and §2.4.3 (exponential law). The measure formulation does not require a service density. -/
public theorem equilibrium_residual_service (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    let m := ∫⁻ x, ENNReal.ofReal x ∂μ
    let ρ := (volume.restrict (Ici 0)).withDensity (fun t ↦ μ (Ioi t) / m)
    (∀ t : ℝ, ENNReal.ofReal (1 - cdf μ t) = μ (Ioi t)) ∧
      (μ (Iio 0) = 0 → 0 < m → m < ∞ →
        (∫⁻ t in Ici 0, μ (Ioi t)) = m ∧ IsProbabilityMeasure ρ ∧
        ∀ n : ℕ, (∫⁻ t, ENNReal.ofReal (t ^ n) ∂ρ) =
          (∫⁻ x, ENNReal.ofReal (x ^ (n + 1)) ∂μ) / ((↑(n + 1) : ℝ≥0∞) * m)) ∧
      (∀ r > 0, μ = expMeasure r → ρ = μ) := by
  intro m ρ
  refine ⟨ofReal_one_sub_cdf_eq_tail μ, ?_, ?_⟩
  · intro hμ hm₀ hm₁
    have hae : ∀ᵐ x ∂μ, 0 ≤ x := by rwa [ae_iff, show {x : ℝ | ¬ 0 ≤ x} = Iio 0 by ext; simp]
    have htail : Measurable (fun t : ℝ ↦ μ (Ioi t)) :=
      Antitone.measurable fun _ _ h ↦ measure_mono (Ioi_subset_Ioi h)
    have hmean : (∫⁻ t in Ici 0, μ (Ioi t)) = m := by
      rw [← restrict_Ioi_eq_restrict_Ici]
      exact (lintegral_eq_lintegral_meas_lt μ hae measurable_id.aemeasurable).symm
    refine ⟨hmean, ⟨?_⟩, ?_⟩
    · change (volume.restrict (Ici 0)).withDensity (fun t ↦ μ (Ioi t) / m) univ = 1
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      simp only [div_eq_mul_inv]
      rw [lintegral_mul_const _ htail, hmean, ENNReal.mul_inv_cancel hm₀.ne' hm₁.ne]
    · intro n
      have hpow : Measurable (fun t : ℝ ↦ ENNReal.ofReal (t ^ n)) := by fun_prop
      have hweighted := lintegral_comp_eq_lintegral_meas_lt_mul μ hae measurable_id.aemeasurable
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
      change (∫⁻ t, ENNReal.ofReal (t ^ n) ∂(volume.restrict (Ici 0)).withDensity
        (fun t ↦ μ (Ioi t) / m)) = _
      rw [lintegral_withDensity_eq_lintegral_mul _ (htail.div_const _) hpow]
      simp only [Pi.mul_apply, div_eq_mul_inv]
      simp_rw [mul_right_comm (μ (Ioi _)) m⁻¹]
      rw [lintegral_mul_const _ (htail.fun_mul hpow), hmoment, div_eq_mul_inv, mul_assoc,
        ENNReal.mul_inv (Or.inr hm₁.ne) (Or.inr hm₀.ne')]
  · rintro r hr rfl
    exact residual_eq_expMeasure hr

end ProbabilityTheory
