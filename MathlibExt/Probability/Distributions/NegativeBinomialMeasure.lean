/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.NegativeBinomial
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import MathlibExt.Probability.Distributions.Gamma

/-!
# The negative binomial law as a measure on `ℕ`

`negBinomialMeasure θ μ` is the measure on `ℕ` that puts mass `ENNReal.ofReal (NB(k; θ, μ))` on
each count `k`, for size `θ` and mean `μ`: the formula `NB(k; θ, μ) = negBinomialReal θ μ k`, with
a negative value read as `0`. For `θ > 0` and `μ ≥ 0` the formula is nonnegative, so the mass of
`k` is `NB(k; θ, μ)`, and the measure is a probability measure with mean `μ`; laws of independent
negative binomial counts can then be formed as products (`MeasureTheory.Measure.pi`).

## Main definitions

* `ProbabilityTheory.negBinomialMeasure θ μ`: the negative binomial law with size `θ` and
  mean `μ`.

## Main results

* `negBinomialMeasure_singleton`: for all real `θ` and `μ`, the mass of `{k}` is
  `ENNReal.ofReal (NB(k; θ, μ))`.
* `negBinomialMeasure_real_singleton`: for `θ > 0` and `μ ≥ 0`, the mass of `{k}` is
  `NB(k; θ, μ)`.
* `isProbabilityMeasure_negBinomialMeasure`: for `θ > 0` and `μ ≥ 0` the total mass is `1`.
* `integral_negBinomialMeasure`: for `θ > 0` and `μ ≥ 0` the mean is `μ`.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory

namespace ProbabilityTheory

/-- The negative binomial law with size `θ` and mean `μ` as a measure on `ℕ`: the count `k` has
mass `NB(k; θ, μ) = θ⁽ᵏ⁾ / k! · (θ / (θ + μ)) ^ θ · (μ / (θ + μ)) ^ k` (`negBinomialReal`). The
parameter domain is `θ > 0`, `μ ≥ 0`, where it is a probability measure with mean `μ`
(`isProbabilityMeasure_negBinomialMeasure`, `integral_negBinomialMeasure`); outside it a negative
value of the formula is read as mass `0`. -/
noncomputable def negBinomialMeasure (θ μ : ℝ) : Measure ℕ :=
  Measure.sum fun k => ENNReal.ofReal (negBinomialReal θ μ k) • Measure.dirac k

/-- The mass of a count `k` is `NB(k; θ, μ)`, read as `0` where the formula is negative. -/
@[simp]
theorem negBinomialMeasure_singleton (θ μ : ℝ) (k : ℕ) :
    negBinomialMeasure θ μ {k} = ENNReal.ofReal (negBinomialReal θ μ k) := by
  rw [negBinomialMeasure, Measure.sum_smul_dirac_singleton]

/-- On the parameter domain the mass of a count `k` is `NB(k; θ, μ)`. -/
theorem negBinomialMeasure_real_singleton {θ μ : ℝ} (hθ : 0 < θ) (hμ : 0 ≤ μ) (k : ℕ) :
    (negBinomialMeasure θ μ).real {k} = negBinomialReal θ μ k := by
  rw [measureReal_def, negBinomialMeasure_singleton,
    ENNReal.toReal_ofReal (negBinomialReal_nonneg hθ hμ k)]

/-- **Normalization.** For `θ > 0` and `μ ≥ 0` the negative binomial law is a probability
measure. -/
theorem isProbabilityMeasure_negBinomialMeasure {θ μ : ℝ} (hθ : 0 < θ) (hμ : 0 ≤ μ) :
    IsProbabilityMeasure (negBinomialMeasure θ μ) :=
  (hasSum_negBinomialReal hθ hμ).isProbabilityMeasure_sum_dirac (negBinomialReal_nonneg hθ hμ)

/-- **Mean.** For `θ > 0` and `μ ≥ 0` the negative binomial law has mean `μ`:
`∫ k, k ∂NB(θ, μ) = μ`. -/
theorem integral_negBinomialMeasure {θ μ : ℝ} (hθ : 0 < θ) (hμ : 0 ≤ μ) :
    ∫ k, (k : ℝ) ∂negBinomialMeasure θ μ = μ := by
  have hm := hasSum_mul_negBinomialReal hθ hμ
  have hc : ∀ k : ℕ, ENNReal.ofReal (negBinomialReal θ μ k) ≠ ⊤ := fun _ => ENNReal.ofReal_ne_top
  have htoReal : ∀ k : ℕ, (ENNReal.ofReal (negBinomialReal θ μ k)).toReal = negBinomialReal θ μ k :=
    fun k => ENNReal.toReal_ofReal (negBinomialReal_nonneg hθ hμ k)
  have hsum : Summable fun k : ℕ =>
      (ENNReal.ofReal (negBinomialReal θ μ k)).toReal * ‖((id k : ℕ) : ℝ)‖ := by
    refine hm.summable.congr fun k => ?_
    simp only [htoReal, id_eq, Real.norm_natCast]
    ring
  have h := hasSum_integral_sum_dirac (f := fun k : ℕ => (k : ℝ)) (x := id) hc hsum
  refine h.unique ?_
  convert hm using 1
  funext k
  simp only [htoReal, id_eq, smul_eq_mul]
  ring

/-- For positive real size and nonnegative mean, the canonical negative-binomial atom at a natural
count is the gamma-ratio formula of Risso et al., equation (1), including count zero. -/
theorem negBinomialMeasure_real_singleton_eq_gamma {θ μ : ℝ} (hθ : 0 < θ) (hμ : 0 ≤ μ) (k : ℕ) :
    (negBinomialMeasure θ μ).real {k} =
      Real.Gamma (θ + k) / (Real.Gamma (k + 1) * Real.Gamma θ) *
        (θ / (θ + μ)) ^ θ * (μ / (θ + μ)) ^ k := by
  rw [negBinomialMeasure_real_singleton hθ hμ, negBinomialReal,
    ProbabilityTheory.Gamma_add_nat_eq hθ, Real.Gamma_nat_eq_factorial]
  field_simp [(Real.Gamma_pos_of_pos hθ).ne']

/-- For positive real size and nonnegative NB mean, a nonnegative observable on natural counts
whose mass-weighted values sum to `m` is integrable against the NB measure, with integral `m`. -/
theorem integrable_and_integral_negBinomialMeasure_of_hasSum {θ μ : ℝ}
    (hθ : 0 < θ) (hμ : 0 ≤ μ) {f : ℕ → ℝ} {m : ℝ}
    (hf : ∀ k, 0 ≤ f k) (hs : HasSum (fun k => f k * negBinomialReal θ μ k) m) :
    Integrable f (negBinomialMeasure θ μ) ∧ (∫ k, f k ∂negBinomialMeasure θ μ) = m := by
  have hn (k : ℕ) := negBinomialReal_nonneg hθ hμ k
  have hsum : Summable (fun k : ℕ => (ENNReal.ofReal (negBinomialReal θ μ k)).toReal * ‖f k‖) := by
    simpa only [ENNReal.toReal_ofReal (hn _), Real.norm_of_nonneg (hf _), mul_comm]
      using hs.summable
  refine ⟨integrable_sum_dirac (x := id) (fun _ => ENNReal.ofReal_ne_top) hsum, ?_⟩
  refine (hasSum_integral_sum_dirac (f := f) (x := id) (fun _ => ENNReal.ofReal_ne_top)
    hsum).unique ?_
  simpa only [id_eq, ENNReal.toReal_ofReal (hn _), smul_eq_mul, mul_comm] using hs

end ProbabilityTheory
