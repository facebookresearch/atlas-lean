/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! # Standard Gaussian reconstruction with the fixed alphabet `{−1,+1}` -/

namespace InformationTheory

open MeasureTheory ProbabilityTheory Set

private noncomputable abbrev γ : Measure ℝ := gaussianReal 0 1
private noncomputable abbrev a₁ : ℝ := Real.sqrt (2 / Real.pi)

private noncomputable def nearest (x : ℝ) : ℝ := if 0 ≤ x then 1 else 0

private noncomputable def flipped (t x : ℝ) : ℝ :=
  if |x| ≤ t then 1 - nearest x else nearest x

private noncomputable def wrong (q : ℝ → ℝ) (x : ℝ) : ℝ :=
  if 0 ≤ x then 1 - q x else q x

private noncomputable def risk (q : ℝ → ℝ) : ℝ :=
  ∫ x, q x * (x - 1) ^ 2 + (1 - q x) * (x + 1) ^ 2 ∂γ

private noncomputable def errorMass (q : ℝ → ℝ) : ℝ := ∫ x, wrong q x ∂γ

private theorem id_int : Integrable (fun x : ℝ => x) γ :=
  memLp_one_iff_integrable.mp (memLp_id_gaussianReal (1 : NNReal))

private theorem sq_int : Integrable (fun x : ℝ => x ^ 2) γ :=
  (memLp_id_gaussianReal 2).integrable_sq

private theorem sq_mean : (∫ x : ℝ, x ^ 2 ∂γ) = 1 := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral (by fun_prop), integral_id_gaussianReal] at h
  simpa using h

-- The absolute first moment `E|N(0,1)| = √(2/π)`, proved here with narrow imports.
private lemma integral_Ioi_mul_exp_neg_half_sq :
    ∫ x in Ioi (0 : ℝ), x * Real.exp (-(1 / 2) * x ^ 2) = 1 := by
  have h := integral_mul_cexp_neg_mul_sq (b := (1 / 2 : ℂ)) (by norm_num)
  have h2 : ∫ r : ℝ in Ioi 0, (r : ℂ) * Complex.exp (-(1 / 2 : ℂ) * (r : ℂ) ^ 2) =
      ((∫ r in Ioi (0 : ℝ), r * Real.exp (-(1 / 2) * r ^ 2) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    push_cast
    ring_nf
  have h3 : ((∫ r in Ioi (0 : ℝ), r * Real.exp (-(1 / 2) * r ^ 2) : ℝ) : ℂ) = 1 := by
    rw [← h2, h]
    norm_num
  exact_mod_cast h3

private theorem integral_abs_gaussianReal :
    ∫ x, |x| ∂(gaussianReal 0 1) = Real.sqrt (2 / Real.pi) := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  let f : ℝ → ℝ := fun y => (Real.sqrt (2 * Real.pi))⁻¹ * (y * Real.exp (-(1 / 2) * y ^ 2))
  have hf : (fun x : ℝ => gaussianPDFReal 0 1 x • |x|) = fun x => f |x| := by
    funext x
    simp only [f, gaussianPDFReal_def, smul_eq_mul, NNReal.coe_one, mul_one, sub_zero, sq_abs]
    rw [show -x ^ 2 / 2 = -(1 / 2) * x ^ 2 by ring]
    ring
  rw [hf, integral_comp_abs]
  simp only [f]
  rw [integral_const_mul, integral_Ioi_mul_exp_neg_half_sq, mul_one]
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [show (2 : ℝ) / Real.pi = 4 / (2 * Real.pi) by
      rw [div_eq_div_iff (by positivity) (by positivity)]; ring, Real.sqrt_div' _
    (by positivity : (0 : ℝ) ≤ 2 * Real.pi), show (4 : ℝ) = 2 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  ring

private theorem nearest_meas : Measurable nearest :=
  Measurable.ite (measurableSet_le measurable_const measurable_id)
    measurable_const measurable_const

private theorem band_meas (t : ℝ) : Measurable (flipped t) :=
  Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
    (measurable_const.sub nearest_meas) nearest_meas

private theorem nearest_mem (x : ℝ) : nearest x ∈ Icc (0 : ℝ) 1 := by
  by_cases h : 0 ≤ x <;> simp [nearest, h]

private theorem band_mem (t x : ℝ) : flipped t x ∈ Icc (0 : ℝ) 1 := by
  by_cases h : |x| ≤ t <;> by_cases hx : 0 ≤ x <;> simp [flipped, nearest, h, hx]

private theorem wrong_mem {q : ℝ → ℝ} (hq : ∀ x, q x ∈ Icc (0 : ℝ) 1) (x : ℝ) :
    wrong q x ∈ Icc (0 : ℝ) 1 := by
  by_cases hx : 0 ≤ x
  · rw [wrong, ite_eq_left hx]
    exact ⟨by linarith [(hq x).2], by linarith [(hq x).1]⟩
  · simpa [wrong, hx] using hq x

private theorem band_wrong (t x : ℝ) :
    wrong (flipped t) x = if |x| ≤ t then 1 else 0 := by
  by_cases h : |x| ≤ t <;> by_cases hx : 0 ≤ x <;> simp [wrong, flipped, nearest, h, hx]

private theorem wrong_int {q : ℝ → ℝ} (hm : Measurable q)
    (hq : ∀ x, q x ∈ Icc (0 : ℝ) 1) :
    Integrable (wrong q) γ ∧ Integrable (fun x => |x| * wrong q x) γ := by
  have he : Measurable (wrong q) :=
    Measurable.ite (measurableSet_le measurable_const measurable_id)
      (measurable_const.sub hm) hm
  constructor
  · apply (integrable_const (μ := γ) (1 : ℝ)).mono' he.aestronglyMeasurable
    filter_upwards [] with x
    simpa only [Real.norm_eq_abs, abs_of_nonneg (wrong_mem hq x).1] using (wrong_mem hq x).2
  · apply id_int.abs.mono' (continuous_abs.measurable.mul he).aestronglyMeasurable
    filter_upwards [] with x
    change ‖|x| * wrong q x‖ ≤ |x|
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (wrong_mem hq x).1)]
    exact mul_le_of_le_one_right (abs_nonneg x) (wrong_mem hq x).2

private theorem risk_decomposition {q : ℝ → ℝ} (hm : Measurable q)
    (hq : ∀ x, q x ∈ Icc (0 : ℝ) 1) :
    risk q = 2 - 2 * a₁ + 4 * ∫ x, |x| * wrong q x ∂γ := by
  have h0 : Integrable (fun x : ℝ => x ^ 2 + 1) γ := sq_int.add (integrable_const _)
  have hb : Integrable (fun x : ℝ => x ^ 2 + 1 - 2 * |x|) γ := h0.sub (id_int.abs.const_mul 2)
  have hbase : (∫ x : ℝ, x ^ 2 + 1 - 2 * |x| ∂γ) = 2 - 2 * a₁ := by
    rw [integral_sub h0 (id_int.abs.const_mul 2), integral_add sq_int (integrable_const _),
      integral_const_mul, sq_mean, integral_abs_gaussianReal]
    simp [a₁, γ]
    ring
  have hi := (wrong_int hm hq).2
  have he (x : ℝ) : q x * (x - 1) ^ 2 + (1 - q x) * (x + 1) ^ 2 =
      (x ^ 2 + 1 - 2 * |x|) + 4 * (|x| * wrong q x) := by
    by_cases h : 0 ≤ x
    · rw [wrong, ite_eq_left h, abs_of_nonneg h]
      ring
    · rw [wrong, ite_eq_right h, abs_of_neg (lt_of_not_ge h)]
      ring
  simp only [risk, he]
  rw [integral_add hb (hi.const_mul 4), hbase, integral_const_mul]

private theorem independent_risk (c : ℝ) : risk (fun _ => c) = 2 := by
  have he (x : ℝ) : c * (x - 1) ^ 2 + (1 - c) * (x + 1) ^ 2 =
      (x ^ 2 + 1) + (2 - 4 * c) * x := by ring
  simp only [risk, he]
  have hsq : Integrable (fun x : ℝ => x ^ 2 + 1) γ := sq_int.add (integrable_const _)
  rw [integral_add hsq (id_int.const_mul _),
    integral_add sq_int (integrable_const _), integral_const_mul, sq_mean]
  simp [γ, integral_id_gaussianReal]
  ring

/-- **Sharp distortion floor for a Gaussian source with binary reconstruction.**
Let `x` be standard normal, and let `q` be a measurable function with values in `[0, 1]`,
giving the probability of reconstructing `x` as `+1` rather than `−1`. Write `R q` for its
expected squared distortion, `e q x` for the probability that its reconstruction disagrees
with the sign rule `s` (which reconstructs `+1` exactly when `0 ≤ x`), and `P q` for the
expected value of `e q x` (the error mass). For real `t`, the band rule `b t` reverses the
sign rule exactly where `|x| ≤ t`. Then:
* `R s = 2 - 2√(2/π)`, and `R q = 2` for every constant `q = c` with `c ∈ [0, 1]`;
* for every real `t`, the error mass `P (b t)` is the Gaussian mass of `{x : |x| ≤ t}`;
* every such `q` satisfies `R q = 2 - 2√(2/π) + 4 E[|x| e q x]`, hence `R s ≤ R q`;
* for every such `q` and every real `t`, `R (b t) + 4t (P q − P (b t)) ≤ R q`.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise V.13, p. 547, asks for the endpoints and rate–distortion curve
of a standard Gaussian source with fixed reproductions `±1`. The two distortion endpoints
(`2 - 2√(2/π)` for the sign rule and `2` for constant rules) answer the endpoint part of
that exercise; the excess identity, the band error mass and the fixed-error-mass comparison are
derived here and are not stated in the exercise. Neither the information-rate right limit
nor the full parametric curve is asserted.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem gaussian_binary_reconstruction_floor :
    let μ := gaussianReal 0 1
    let R := fun q : ℝ → ℝ =>
      ∫ x, q x * (x - 1) ^ 2 + (1 - q x) * (x + 1) ^ 2 ∂μ
    let e := fun (q : ℝ → ℝ) (x : ℝ) => if 0 ≤ x then 1 - q x else q x
    let P := fun q : ℝ → ℝ => ∫ x, e q x ∂μ
    let s := fun x : ℝ => if 0 ≤ x then (1 : ℝ) else 0
    let b := fun (t x : ℝ) => if |x| ≤ t then 1 - s x else s x
    let D₀ := 2 - 2 * Real.sqrt (2 / Real.pi)
    R s = D₀ ∧ (∀ c ∈ Icc (0 : ℝ) 1, R (fun _ => c) = 2) ∧
      (∀ t : ℝ, P (b t) = μ.real {x : ℝ | |x| ≤ t}) ∧
      ∀ q : ℝ → ℝ, Measurable q → (∀ x, q x ∈ Icc (0 : ℝ) 1) →
        R q = D₀ + 4 * (∫ x, |x| * e q x ∂μ) ∧ R s ≤ R q ∧
        ∀ t : ℝ, R (b t) + 4 * t * (P q - P (b t)) ≤ R q := by
  intro μ R e P s b D₀
  have hs : risk nearest = 2 - 2 * a₁ := by
    have he (x : ℝ) : wrong nearest x = 0 := by
      by_cases h : 0 ≤ x <;> simp [wrong, nearest, h]
    simpa [he] using risk_decomposition nearest_meas nearest_mem
  refine ⟨hs, fun c _ => independent_risk c, ?_, ?_⟩
  · intro t
    let B := {x : ℝ | |x| ≤ t}
    have hB : MeasurableSet B := measurableSet_le continuous_abs.measurable measurable_const
    have hi : wrong (flipped t) = B.indicator (fun _ => (1 : ℝ)) := by
      funext x
      rw [band_wrong]
      rfl
    change (∫ x, wrong (flipped t) x ∂γ) = γ.real B
    rw [hi, integral_indicator hB, setIntegral_const]
    simp
  · intro q hm hq
    have hd := risk_decomposition hm hq
    have hpos : 0 ≤ ∫ x, |x| * wrong q x ∂γ :=
      integral_nonneg fun x => mul_nonneg (abs_nonneg x) (wrong_mem hq x).1
    refine ⟨hd, ?_, ?_⟩
    · change risk nearest ≤ risk q
      linarith only [hs, hd, hpos]
    · intro t
      have hdb := risk_decomposition (band_meas t) (band_mem t)
      obtain ⟨hqI, hwqI⟩ := wrong_int hm hq
      obtain ⟨hbI, hwbI⟩ := wrong_int (band_meas t) (band_mem t)
      have hcmp :
          (∫ x, |x| * wrong (flipped t) x + t * wrong q x ∂γ) ≤
            ∫ x, |x| * wrong q x + t * wrong (flipped t) x ∂γ := by
        apply integral_mono (hwbI.add (hqI.const_mul t)) (hwqI.add (hbI.const_mul t))
        intro x
        change |x| * wrong (flipped t) x + t * wrong q x ≤
          |x| * wrong q x + t * wrong (flipped t) x
        rw [band_wrong]
        by_cases h : |x| ≤ t
        · rw [ite_eq_left h]
          nlinarith only [mul_nonneg (sub_nonneg.mpr h)
            (sub_nonneg.mpr (wrong_mem hq x).2)]
        · rw [ite_eq_right h]
          nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) (wrong_mem hq x).1]
      rw [integral_add hwbI (hqI.const_mul t), integral_add hwqI (hbI.const_mul t),
        integral_const_mul, integral_const_mul] at hcmp
      change risk (flipped t) + 4 * t * (errorMass q - errorMass (flipped t)) ≤ risk q
      dsimp only [errorMass]
      rw [hd, hdb]
      nlinarith only [hcmp]

end InformationTheory
