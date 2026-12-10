/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.WaldErrorRateThresholdBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Tests for Wald error-rate threshold bounds

Corollaries of
`Domains.Biology.WaldErrorRateThresholdBounds.sprt_errorRate_threshold_bounds`,
exercising both cases the statement distinguishes: the reciprocal-threshold inequalities give
strict separation of the error-odds ratios from one, and the zero-overshoot logarithm equalities
combine into a single closed form for the threshold gap `b - a`.

## References

* A. Wald, "Sequential tests of statistical hypotheses", Annals of Mathematical
  Statistics 16(2) (1945), 117–186, §3, https://doi.org/10.1214/aoms/1177731118
* R. Bogacz, E. Brown, J. Moehlis, P. Holmes and J. D. Cohen, "The physics of optimal decision
  making: a formal analysis of models of performance in two-alternative forced-choice tasks",
  Psychological Review 113(4) (2006), 700–765, Appendix A, "Thresholds for the SPRT",
  Eqs. (A7)–(A9), https://doi.org/10.1037/0033-295X.113.4.700
-/

namespace DomainsTest.Biology.WaldErrorRateThresholdBounds

open MeasureTheory

/-- The reciprocal-threshold bounds strictly separate the error-odds ratios from one:
`(1 - β) / α > 1` since `e ^ b > 1`, and `β / (1 - α) < 1` since `e ^ a < 1`. -/
theorem wald_errorRate_reciprocal_strict
    {X : Type*} [MeasurableSpace X] (P₀ P₁ : Measure X)
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    (hDistinct : P₀ ≠ P₁) (h₁₀ : P₁ ≪ P₀) (h₀₁ : P₀ ≪ P₁)
    (a b : ℝ) (ha : a < 0) (hb : 0 < b)
    (hFinite₀ : ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => P₀),
      sprtTime P₀ P₁ h₁₀ h₀₁ a b ω < ⊤)
    (hFinite₁ : ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => P₁),
      sprtTime P₀ P₁ h₁₀ h₀₁ a b ω < ⊤)
    (α β : ℝ)
    (hα : α = (Measure.infinitePi (fun _ : ℕ => P₀)).real
      (sprtAcceptOne P₀ P₁ h₁₀ h₀₁ a b))
    (hβ : β = (Measure.infinitePi (fun _ : ℕ => P₁)).real
      (sprtAcceptZero P₀ P₁ h₁₀ h₀₁ a b))
    (hα₀ : 0 < α) (hα₁ : α < 1) (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    1 < (1 - β) / α ∧ β / (1 - α) < 1 := by
  have h := Domains.Biology.WaldErrorRateThresholdBounds.sprt_errorRate_threshold_bounds
    P₀ P₁ hDistinct h₁₀ h₀₁ a b ha hb hFinite₀ hFinite₁ α β hα hβ hα₀ hα₁ hβ₀ hβ₁
  obtain ⟨-, -, hexp_b, hβ_div, -, -⟩ := h
  have hb1 : 1 < Real.exp b := Real.one_lt_exp_iff.mpr hb
  have ha1 : Real.exp a < 1 := Real.exp_lt_one_iff.mpr ha
  exact ⟨lt_of_lt_of_le hb1 hexp_b, lt_of_le_of_lt hβ_div ha1⟩

/-- Under zero overshoot, the two logarithm equalities combine into a single closed form for
the threshold gap `b - a`. -/
theorem wald_errorRate_log_gap
    {X : Type*} [MeasurableSpace X] (P₀ P₁ : Measure X)
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    (hDistinct : P₀ ≠ P₁) (h₁₀ : P₁ ≪ P₀) (h₀₁ : P₀ ≪ P₁)
    (a b : ℝ) (ha : a < 0) (hb : 0 < b)
    (hFinite₀ : ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => P₀),
      sprtTime P₀ P₁ h₁₀ h₀₁ a b ω < ⊤)
    (hFinite₁ : ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => P₁),
      sprtTime P₀ P₁ h₁₀ h₀₁ a b ω < ⊤)
    (α β : ℝ)
    (hα : α = (Measure.infinitePi (fun _ : ℕ => P₀)).real
      (sprtAcceptOne P₀ P₁ h₁₀ h₀₁ a b))
    (hβ : β = (Measure.infinitePi (fun _ : ℕ => P₁)).real
      (sprtAcceptZero P₀ P₁ h₁₀ h₀₁ a b))
    (hα₀ : 0 < α) (hα₁ : α < 1) (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (hZero₀ : ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => P₀),
      ∀ n : ℕ, sprtTime P₀ P₁ h₁₀ h₀₁ a b ω = (n : WithTop ℕ) →
        llrSum P₀ P₁ h₁₀ h₀₁ n ω = a ∨ llrSum P₀ P₁ h₁₀ h₀₁ n ω = b)
    (hZero₁ : ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => P₁),
      ∀ n : ℕ, sprtTime P₀ P₁ h₁₀ h₀₁ a b ω = (n : WithTop ℕ) →
        llrSum P₀ P₁ h₁₀ h₀₁ n ω = a ∨ llrSum P₀ P₁ h₁₀ h₀₁ n ω = b) :
    b - a = Real.log (((1 - β) * (1 - α)) / (α * β)) := by
  have h := Domains.Biology.WaldErrorRateThresholdBounds.sprt_errorRate_threshold_bounds
    P₀ P₁ hDistinct h₁₀ h₀₁ a b ha hb hFinite₀ hFinite₁ α β hα hβ hα₀ hα₁ hβ₀ hβ₁
  obtain ⟨-, -, -, -, -, hzero⟩ := h
  obtain ⟨-, -, hb_eq, ha_eq⟩ := hzero hZero₀ hZero₁
  have h1α : 0 < 1 - α := by linarith
  have h1β : 0 < 1 - β := by linarith
  have hαne : α ≠ 0 := hα₀.ne'
  have hβne : β ≠ 0 := hβ₀.ne'
  have h1αne : (1 - α) ≠ 0 := h1α.ne'
  have h1βne : (1 - β) ≠ 0 := h1β.ne'
  have hXne : (1 - β) / α ≠ 0 := div_ne_zero h1βne hαne
  have hYne : β / (1 - α) ≠ 0 := div_ne_zero hβne h1αne
  rw [hb_eq, ha_eq, ← Real.log_div hXne hYne]
  congr 1
  field_simp

end DomainsTest.Biology.WaldErrorRateThresholdBounds
