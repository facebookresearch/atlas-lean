/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.Logistic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Logistic displacement and constant differential reporting

Two exponentially growing variant incidences give a logistic frequency whose log-odds slope
is the difference of their growth rates. Constant reporting probabilities shift the intercept.

The frequency of variant 2 among new infections is the existing logistic solution
`MathlibExt.Biology.Dynamics.Logistic.logistic` with rate `r₂ - r₁`, carrying capacity `1`
and initial frequency `a₂ / (a₁ + a₂)`; its log-odds are linear in time with slope `r₂ - r₁`,
and it tends to `1` when the rate difference is positive. With constant reporting
probabilities, the share of expected reported incidence is the same logistic solution with
initial amplitudes scaled by the reporting probabilities; the log-odds intercept shifts by
`log (x₂ / x₁)` while the slope is preserved, and the share is constant when the growth rates
agree. All of this is packaged in `logisticDisplacement_differentialReporting`.

Source: N. G. Davies, S. Abbott, R. C. Barnard et al., "Estimated transmissibility and impact of
SARS-CoV-2 lineage B.1.1.7 in England", Science 372 (2021), eabg3055, Materials and methods,
"Competitive advantage and increased growth rate" and "Apparent growth of VOC 202012/01 not a
result of testing artifacts", https://doi.org/10.1126/science.abg3055.
-/

@[expose] public section

set_option autoImplicit false

namespace Domains.Biology.LogisticDisplacement

open Real Filter
open scoped Topology
open MathlibExt.Biology.Dynamics.Logistic (logistic)

/-- The incidence of variant 2 factors through the incidence of variant 1 and the relative
growth factor: `e^{r₂ t} = e^{r₁ t} e^{(r₂ - r₁) t}`. -/
private theorem exp_variant_two (r₁ r₂ t : ℝ) :
    exp (r₂ * t) = exp (r₁ * t) * exp ((r₂ - r₁) * t) := by
  have h : r₂ * t = r₁ * t + (r₂ - r₁) * t := by ring
  rw [h, exp_add]

/-- The true frequency is the logistic solution with rate `r₂ - r₁`, carrying capacity `1` and
initial frequency `a₂ / (a₁ + a₂)`: factoring the common `e^{r₁ t}` out of the numerator and
the denominator leaves `a₂ e^{(r₂ - r₁) t} / (a₁ + a₂ e^{(r₂ - r₁) t)}`, the logistic formula. -/
private theorem freq_eq_logistic {a₁ a₂ r₁ r₂ : ℝ} (t : ℝ) (ha₁ : 0 < a₁)
    (ha₂ : 0 < a₂) :
    a₂ * exp (r₂ * t) / (a₁ * exp (r₁ * t) + a₂ * exp (r₂ * t)) =
      logistic (r₂ - r₁) 1 (a₂ / (a₁ + a₂)) t := by
  have hsum : (0 : ℝ) < a₁ + a₂ := add_pos ha₁ ha₂
  have hsum' : a₁ + a₂ ≠ 0 := ne_of_gt hsum
  have hden : (0 : ℝ) < 1 + a₂ / (a₁ + a₂) * (exp ((r₂ - r₁) * t) - 1) :=
    MathlibExt.Biology.Dynamics.Logistic.logistic_denom_pos one_pos (div_pos ha₂ hsum)
      (Or.inr ((div_le_one hsum).mpr (le_add_of_nonneg_left ha₁.le)))
  rw [exp_variant_two r₁ r₂ t]
  have hden1 : a₁ * exp (r₁ * t) + a₂ * (exp (r₁ * t) * exp ((r₂ - r₁) * t)) ≠ 0 := by
    have h : (0 : ℝ) < a₁ * exp (r₁ * t) + a₂ * (exp (r₁ * t) * exp ((r₂ - r₁) * t)) := by
      positivity
    exact ne_of_gt h
  unfold logistic
  rw [div_eq_div_iff hden1 hden.ne']
  field_simp
  ring

/-- The log-odds of the frequency are linear in time with slope `r₂ - r₁`: the odds
`p t / (1 - p t)` equal `(a₂ / a₁) e^{(r₂ - r₁) t}`. -/
private theorem logit_freq {a₁ a₂ r₁ r₂ : ℝ} (t : ℝ) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    log (a₂ * exp (r₂ * t) / (a₁ * exp (r₁ * t) + a₂ * exp (r₂ * t)) /
      (1 - a₂ * exp (r₂ * t) / (a₁ * exp (r₁ * t) + a₂ * exp (r₂ * t)))) =
      log (a₂ / a₁) + (r₂ - r₁) * t := by
  have hsum : (0 : ℝ) < a₁ + a₂ := add_pos ha₁ ha₂
  have hx₀ : (0 : ℝ) < a₂ / (a₁ + a₂) := div_pos ha₂ hsum
  have h_lt_one : a₂ / (a₁ + a₂) < 1 := (div_lt_one hsum).mpr (lt_add_of_pos_left a₂ ha₁)
  have hlogit :=
    MathlibExt.Biology.Dynamics.Logistic.logit_logistic hx₀ h_lt_one (r₂ - r₁) t
  have hodds : a₂ / (a₁ + a₂) / (1 - a₂ / (a₁ + a₂)) = a₂ / a₁ := by
    have ha₁' : a₁ ≠ 0 := ha₁.ne'
    have hsum' : a₁ + a₂ ≠ 0 := ne_of_gt hsum
    have h1 : (1 : ℝ) - a₂ / (a₁ + a₂) = a₁ / (a₁ + a₂) := by
      field_simp
      ring
    rw [h1]
    field_simp
  rw [freq_eq_logistic t ha₁ ha₂, hlogit, hodds]

/-- With equal growth rates the reported share is constant in time: the common exponential
factor cancels from the numerator and the denominator. -/
private theorem freq_const_of_eq {a₁ a₂ x₁ x₂ r₁ r₂ : ℝ} (t : ℝ) (hEq : r₁ = r₂) :
    a₂ * x₂ * exp (r₂ * t) / (a₁ * x₁ * exp (r₁ * t) + a₂ * x₂ * exp (r₂ * t)) =
      a₂ * x₂ / (a₁ * x₁ + a₂ * x₂) := by
  rw [hEq]
  have hE : (0 : ℝ) < exp (r₂ * t) := exp_pos _
  have h1 : a₂ * x₂ * exp (r₂ * t) = exp (r₂ * t) * (a₂ * x₂) := by ring
  have h2 : a₁ * x₁ * exp (r₂ * t) + a₂ * x₂ * exp (r₂ * t) =
      exp (r₂ * t) * (a₁ * x₁ + a₂ * x₂) := by ring
  rw [h2, h1, mul_div_mul_left _ _ hE.ne']

/-- Constant reporting multiplies the initial amplitudes, shifting the log-odds intercept by
`log (x₂ / x₁)`: `log (a₂ x₂ / (a₁ x₁)) = log (a₂ / a₁) + log (x₂ / x₁)`. -/
private theorem log_report_shift {a₁ a₂ x₁ x₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) :
    log (a₂ * x₂ / (a₁ * x₁)) = log (a₂ / a₁) + log (x₂ / x₁) := by
  have ha₁' : a₁ ≠ 0 := ha₁.ne'
  have ha₂' : a₂ ≠ 0 := ha₂.ne'
  have hx₁' : x₁ ≠ 0 := hx₁.ne'
  have hx₂' : x₂ ≠ 0 := hx₂.ne'
  rw [log_div (mul_ne_zero ha₂' hx₂') (mul_ne_zero ha₁' hx₁'), log_div ha₂' ha₁',
    log_div hx₂' hx₁', log_mul ha₂' hx₂', log_mul ha₁' hx₁']
  ring

set_option linter.unusedVariables false in
/-- **Logistic displacement and invariance under differential reporting.** For positive initial
incidences `a₁`, `a₂` and arbitrary real growth rates `r₁`, `r₂`, the true frequency `p` is the
existing logistic solution with rate `r₂ - r₁`, carrying capacity `1` and initial frequency
`a₂ / (a₁ + a₂)`. Its log-odds have slope `r₂ - r₁`, and it tends to `1` at positive infinity
when that rate is positive.

For constant reporting probabilities `x₁`, `x₂` in `(0, 1]`, the share `q` of expected reported
incidence is the same logistic solution with initial amplitudes `a₁ * x₁`, `a₂ * x₂`.
Reporting shifts the log-odds intercept by `log (x₂ / x₁)` and preserves the slope. If the growth
rates are equal, `q` is constant. This `q` is a ratio of expected incidences, rather than the
expectation of the random observed fraction. Random observed fractions may fluctuate even under
equal growth.

Source: N. G. Davies, S. Abbott, R. C. Barnard et al., "Estimated transmissibility and impact of
SARS-CoV-2 lineage B.1.1.7 in England", Science 372 (2021), eabg3055, Materials and methods,
"Competitive advantage and increased growth rate" and "Apparent growth of VOC 202012/01 not a
result of testing artifacts", https://doi.org/10.1126/science.abg3055. -/
public theorem logisticDisplacement_differentialReporting {a₁ a₂ : ℝ} (r₁ r₂ : ℝ)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    let p : ℝ → ℝ := fun t =>
      a₂ * exp (r₂ * t) / (a₁ * exp (r₁ * t) + a₂ * exp (r₂ * t))
    (∀ t : ℝ, p t = logistic (r₂ - r₁) 1 (a₂ / (a₁ + a₂)) t) ∧
    (∀ t : ℝ, log (p t / (1 - p t)) = log (a₂ / a₁) + (r₂ - r₁) * t) ∧
    (0 < r₂ - r₁ → Tendsto p atTop (𝓝 1)) ∧
    (∀ (x₁ x₂ : ℝ) (hx₁ : 0 < x₁) (hx₁_le : x₁ ≤ 1) (hx₂ : 0 < x₂) (hx₂_le : x₂ ≤ 1),
      let q : ℝ → ℝ := fun t =>
        a₂ * x₂ * exp (r₂ * t) /
          (a₁ * x₁ * exp (r₁ * t) + a₂ * x₂ * exp (r₂ * t))
      (∀ t : ℝ, q t = logistic (r₂ - r₁) 1
        (a₂ * x₂ / (a₁ * x₁ + a₂ * x₂)) t) ∧
      (∀ t : ℝ, log (q t / (1 - q t)) =
        log (a₂ * x₂ / (a₁ * x₁)) + (r₂ - r₁) * t) ∧
      (∀ t : ℝ, log (q t / (1 - q t)) = log (p t / (1 - p t)) + log (x₂ / x₁)) ∧
      (r₁ = r₂ → ∀ t : ℝ, q t = a₂ * x₂ / (a₁ * x₁ + a₂ * x₂))) := by
  intro p
  refine ⟨fun t => freq_eq_logistic t ha₁ ha₂, fun t => logit_freq t ha₁ ha₂, ?_, ?_⟩
  · intro hr
    have hx₀ : (0 : ℝ) < a₂ / (a₁ + a₂) := div_pos ha₂ (add_pos ha₁ ha₂)
    exact Tendsto.congr (fun t => (freq_eq_logistic t ha₁ ha₂).symm)
      (MathlibExt.Biology.Dynamics.Logistic.tendsto_logistic_atTop hr hx₀)
  · intro x₁ x₂ hx₁ _ hx₂ _ q
    have hA₁ : (0 : ℝ) < a₁ * x₁ := mul_pos ha₁ hx₁
    have hA₂ : (0 : ℝ) < a₂ * x₂ := mul_pos ha₂ hx₂
    refine ⟨fun t => freq_eq_logistic t hA₁ hA₂, fun t => logit_freq t hA₁ hA₂, ?_, ?_⟩
    · intro t
      have hq : log (q t / (1 - q t)) = log (a₂ * x₂ / (a₁ * x₁)) + (r₂ - r₁) * t :=
        logit_freq t hA₁ hA₂
      have hp : log (p t / (1 - p t)) = log (a₂ / a₁) + (r₂ - r₁) * t :=
        logit_freq t ha₁ ha₂
      rw [hq, hp, log_report_shift ha₁ ha₂ hx₁ hx₂]
      ring
    · intro hEq t
      exact freq_const_of_eq t hEq

end Domains.Biology.LogisticDisplacement
