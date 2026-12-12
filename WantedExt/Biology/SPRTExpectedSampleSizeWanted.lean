/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Statistics.SequentialAnalysis
public import MathlibExt.Probability.WaldEquation
public import Mathlib.InformationTheory.KullbackLeibler.Basic

/-! # Expected sample size of the sequential probability ratio test -/

@[expose] public section

namespace WantedExt.Biology.SPRTExpectedSampleSizeWanted

open MeasureTheory
open scoped ENNReal

/-- Wald's equation gives the expected sample size of the SPRT under each hypothesis:
`E₁[N] = E₁[Λ_N] / KL(P₁ ‖ P₀)` and `E₀[N] = -E₀[Λ_N] / KL(P₀ ‖ P₁)`.
Distinct mutually absolutely continuous probability laws with an integrable
log-likelihood increment under both laws have finite, strictly positive KL divergences,
identified with `E₁[Z]` and `-E₀[Z]`, respectively.
Under the null the identity carries a minus sign: since `E₀[Z] < 0`, Wald's equation
gives `E₀[N] = E₀[Λ_N] / E₀[Z]`, i.e. `-E₀[Λ_N] / KL(P₀ ‖ P₁)`; the unsigned quotient
would be negative (for instance for Bernoulli trials with success probabilities `1/3`
under `P₀` and `2/3` under `P₁`).

The observations have the countable i.i.d. product laws `μ₀` and `μ₁`; coordinate `0`
is the first observation. Finite extended means `m₀` and `m₁` ensure almost-sure
termination, so Mathlib's `stoppedValue` agrees almost surely with the stopped statistic.
The error rates are `α = μ₀(accept P₁)` and `β = μ₁(accept P₀)`.
If the stopped statistic takes only the two boundary values almost surely under a law,
its corresponding zero-overshoot formula is an exact equality.
No approximation error is asserted when overshoot is possible.

Sources: A. Wald, "Sequential tests of statistical hypotheses", Annals of Mathematical
Statistics 16(2) (1945), 117–186, §3, https://doi.org/10.1214/aoms/1177731118;
D. Siegmund, Sequential Analysis: Tests and Confidence Intervals, Springer (1985),
Ch. II, §2, https://doi.org/10.1007/978-1-4757-1862-1;
R. Bogacz, E. Brown, J. Moehlis, P. Holmes, and J. D. Cohen, "The physics of optimal
decision making: a formal analysis of models of performance in two-alternative
forced-choice tasks", Psychological Review 113(4) (2006), 700–765, Appendix A,
Eqs. (A10)–(A11), https://doi.org/10.1037/0033-295X.113.4.700. -/
public theorem_wanted sprt_expected_sample_size
    {X : Type*} [MeasurableSpace X]
    (P₀ P₁ : Measure X) [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    (hne : P₀ ≠ P₁) (h₁₀ : P₁ ≪ P₀) (h₀₁ : P₀ ≪ P₁)
    (hZ₀ : Integrable (llr P₁ P₀) P₀)
    (hZ₁ : Integrable (llr P₁ P₀) P₁)
    (a b : ℝ) (ha : a < 0) (hb : 0 < b) :
    let μ₀ := Measure.infinitePi (fun _ : ℕ => P₀)
    let μ₁ := Measure.infinitePi (fun _ : ℕ => P₁)
    let N := sprtTime P₀ P₁ h₁₀ h₀₁ a b
    let Λ := stoppedValue (llrSum P₀ P₁ h₁₀ h₀₁) N
    let m₀ := ∫⁻ ω, ENat.toENNReal (N ω) ∂μ₀
    let m₁ := ∫⁻ ω, ENat.toENNReal (N ω) ∂μ₁
    let K₀ := _root_.InformationTheory.klDiv P₀ P₁
    let K₁ := _root_.InformationTheory.klDiv P₁ P₀
    let α := μ₀.real (sprtAcceptOne P₀ P₁ h₁₀ h₀₁ a b)
    let β := μ₁.real (sprtAcceptZero P₀ P₁ h₁₀ h₀₁ a b)
    ∀ (hN₀ : m₀ < ∞) (hN₁ : m₁ < ∞),
      K₁ < ∞ ∧ 0 < K₁.toReal ∧
      K₁.toReal = (∫ x, llr P₁ P₀ x ∂P₁) ∧
      K₀ < ∞ ∧ 0 < K₀.toReal ∧
      K₀.toReal = -(∫ x, llr P₁ P₀ x ∂P₀) ∧
      (∀ᵐ ω ∂μ₁, N ω ≠ ⊤) ∧
      (∀ᵐ ω ∂μ₀, N ω ≠ ⊤) ∧
      m₁.toReal = (∫ ω, Λ ω ∂μ₁) / K₁.toReal ∧
      m₀.toReal = -(∫ ω, Λ ω ∂μ₀) / K₀.toReal ∧
      ((∀ᵐ ω ∂μ₁, Λ ω ∈ ({a, b} : Set ℝ)) →
        m₁.toReal = ((1 - β) * b + β * a) / K₁.toReal) ∧
      ((∀ᵐ ω ∂μ₀, Λ ω ∈ ({a, b} : Set ℝ)) →
        m₀.toReal = (-(1 - α) * a - α * b) / K₀.toReal)

end WantedExt.Biology.SPRTExpectedSampleSizeWanted
