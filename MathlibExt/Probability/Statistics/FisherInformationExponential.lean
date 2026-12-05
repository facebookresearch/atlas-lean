/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.FisherInformation
import MathlibExt.Probability.Distributions.ExponentialMoments
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Fisher information of exponential laws with a varying rate

For a rate function `r : ℝ → ℝ`, the functions `x ↦ r(θ) e^{-r(θ) x}` are the densities, with
respect to Lebesgue measure on `(0, ∞)`, of the exponential laws of rate `r(θ)`. This file shows
that each is a probability density when `r(θ) > 0`, and that the Fisher information of the
family at `θ` is `(r'(θ) / r(θ))²` when moreover `r` has derivative `r'(θ)` at `θ`. It also
shows that the measure `lawOf ν p θ` with an integrable, almost everywhere nonnegative density
`p θ` is a probability measure iff `∫ p θ dν = 1`.

## Main results

* `isProbabilityMeasure_lawOf_iff`: for `p θ` integrable with respect to `ν` and almost
  everywhere nonnegative, `lawOf ν p θ` is a probability measure iff `∫ p θ dν = 1`.
* `isProbabilityMeasure_lawOf_exponential`: for `r(θ) > 0`, the measure with density
  `x ↦ r(θ) e^{-r(θ) x}` on `(0, ∞)` is a probability measure.
* `fisherInformation_exponential`: for `r(θ) > 0` and `r` with derivative `r'` at `θ`, the
  family `x ↦ r(θ) e^{-r(θ) x}` has Fisher information `(r' / r(θ))²` at `θ`.

## References

* E. Kwessi, "Information theory in a Darwinian evolution population dynamics model",
  arXiv:2403.05044 (2024), Section 2, Example 1 (the rate `r(θ) = θ`).
-/

@[expose] public section

namespace MathlibExt.Probability.Statistics.FisherInformation

open MeasureTheory Set Real

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- **Laws with a density that integrates to one.** For a family `p` of real functions on `𝓧`
and a parameter `θ` such that `p θ` is integrable with respect to `ν` and nonnegative
`ν`-almost everywhere, the measure `lawOf ν p θ` with density `p θ` with respect to `ν` is a
probability measure iff `∫ p θ dν = 1`.

Source: derived here. -/
theorem isProbabilityMeasure_lawOf_iff {Θ : Type*} {ν : Measure 𝓧} {p : Θ → 𝓧 → ℝ} {θ : Θ}
    (hint : Integrable (p θ) ν) (hnn : 0 ≤ᵐ[ν] p θ) :
    IsProbabilityMeasure (lawOf ν p θ) ↔ ∫ x, p θ x ∂ν = 1 := by
  rw [isProbabilityMeasure_iff, lawOf, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal hint hnn,
    ENNReal.ofReal_eq_one]

/-- The density `x ↦ r e^{-r x}` is integrable on `(0, ∞)` for `r > 0`. -/
private lemma integrableOn_exponential {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun x => r * exp (-(r * x))) (Ioi 0) := by
  have h : IntegrableOn (fun x => r * exp (-r * x)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hr) 0).const_mul r
  simpa only [neg_mul] using h

/-- **Exponential densities with a varying rate integrate to one.** For a rate function
`r : ℝ → ℝ` and a parameter `θ` with `r θ > 0`, the measure with density `x ↦ r θ e^{-r θ x}`
with respect to Lebesgue measure on `(0, ∞)` is a probability measure.

Source: derived here. -/
theorem isProbabilityMeasure_lawOf_exponential {r : ℝ → ℝ} {θ : ℝ} (hr : 0 < r θ) :
    IsProbabilityMeasure
      (lawOf (volume.restrict (Ioi 0)) (fun θ x => r θ * exp (-(r θ * x))) θ) := by
  have := ProbabilityTheory.isProbabilityMeasure_expMeasure hr
  rw [isProbabilityMeasure_lawOf_iff (p := fun θ x => r θ * exp (-(r θ * x))) (θ := θ)
    (integrableOn_exponential hr) (ae_of_all _ fun x => (mul_pos hr (exp_pos _)).le)]
  have h := ProbabilityTheory.integral_expMeasure_eq_setIntegral hr (fun _ => 1)
  simp only [mul_one, integral_const, smul_eq_mul, probReal_univ] at h
  exact h.symm

/-- **Fisher information of exponential laws with a varying rate.** For a rate function
`r : ℝ → ℝ` with derivative `r'` at `θ` and `r θ > 0`, the family of densities
`x ↦ r θ e^{-r θ x}` with respect to Lebesgue measure on `(0, ∞)` has Fisher information
`(r' / r θ)²` at `θ`.

Source: E. Kwessi, "Information theory in a Darwinian evolution population dynamics model",
arXiv:2403.05044 (2024), Example 1, for the rate `r θ = θ`, with information `1 / θ²`; the
general rate is derived here. -/
theorem fisherInformation_exponential {r : ℝ → ℝ} {r' θ : ℝ} (hd : HasDerivAt r r' θ)
    (hr : 0 < r θ) :
    fisherInformation (volume.restrict (Ioi 0)) (fun θ x => r θ * exp (-(r θ * x))) θ =
      (r' / r θ) ^ 2 := by
  have := ProbabilityTheory.isProbabilityMeasure_expMeasure hr
  -- the score integrand, as a multiple of the exponential density
  have hderiv : ∀ x, deriv (fun θ' => r θ' * exp (-(r θ' * x))) θ =
      r' * exp (-(r θ * x)) * (1 - r θ * x) := by
    intro x
    have h1 : HasDerivAt (fun θ' => -(r θ' * x)) (-(r' * x)) θ := (hd.mul_const x).neg
    have h2 : HasDerivAt (fun θ' => r θ' * exp (-(r θ' * x)))
        (r' * exp (-(r θ * x)) + r θ * (exp (-(r θ * x)) * -(r' * x))) θ := hd.mul h1.exp
    rw [h2.deriv]
    ring
  have hint : ∀ x, deriv (fun θ' => r θ' * exp (-(r θ' * x))) θ ^ 2 /
      (r θ * exp (-(r θ * x))) =
      r θ * exp (-(r θ * x)) * ((r' / r θ) ^ 2 * (1 - r θ * x) ^ 2) := by
    intro x
    rw [hderiv]
    field_simp
  simp only [fisherInformation]
  simp_rw [hint]
  rw [← ProbabilityTheory.integral_expMeasure_eq_setIntegral hr]
  -- the second moment of `1 - r X` for `X` exponential of rate `r`
  have hA : Integrable (fun x : ℝ => (-2 * r θ * (r' / r θ) ^ 2) * x)
      (ProbabilityTheory.expMeasure (r θ)) :=
    (ProbabilityTheory.integrable_id_expMeasure hr).const_mul _
  have hB : Integrable (fun x : ℝ => (r θ ^ 2 * (r' / r θ) ^ 2) * x ^ 2)
      (ProbabilityTheory.expMeasure (r θ)) :=
    (ProbabilityTheory.integrable_pow_expMeasure hr 2).const_mul _
  have hAB : Integrable (fun x : ℝ => (-2 * r θ * (r' / r θ) ^ 2) * x +
      (r θ ^ 2 * (r' / r θ) ^ 2) * x ^ 2) (ProbabilityTheory.expMeasure (r θ)) := hA.add hB
  have hexp : ∀ x : ℝ, (r' / r θ) ^ 2 * (1 - r θ * x) ^ 2 =
      (r' / r θ) ^ 2 + ((-2 * r θ * (r' / r θ) ^ 2) * x +
        (r θ ^ 2 * (r' / r θ) ^ 2) * x ^ 2) := by
    intro x
    ring
  simp_rw [hexp]
  rw [integral_add (integrable_const _) hAB, integral_add hA hB, integral_const_mul,
    integral_const_mul,
    integral_const, ProbabilityTheory.integral_id_expMeasure hr,
    ProbabilityTheory.integral_sq_expMeasure hr]
  simp only [probReal_univ, smul_eq_mul, one_mul]
  field_simp
  ring

end MathlibExt.Probability.Statistics.FisherInformation
