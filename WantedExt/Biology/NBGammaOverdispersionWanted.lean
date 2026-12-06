/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Moments.Variance

@[expose] public section

namespace WantedExt.Biology.NBGammaOverdispersionWanted

open MeasureTheory ProbabilityTheory Real

/-- **Overdispersion decomposition in the negative binomial gamma mixed model.**
For one cell, `x` and `β` are its fixed predictors and coefficients, `lib > 0` is its library
size, `s = σ² > 0` is the subject variance component, and `φ > 0` is the real-valued NB size.
The hypothesis `hNB` specifies the conditional NB probability mass function with mean
`lib * exp (∑ i, x i * β i) * w` and size `φ`. The Markov kernel supplies measurable
conditional probability laws. Its values at nonpositive effects are immaterial because the
positive-parameter gamma law is supported on positive effects.

The subject law has shape `α` and rate `rate`. It matches the mean and variance of
`exp(N(0, s))`. The marginal variance separates Poisson variation, subject excess
`m² * (exp s - 1)`, and cell excess averaged over subjects `m² * exp s / φ`.
The last two equalities identify these excess terms. This is the one-cell instance of the
model with independent subject effects; independence across subjects is not needed for
one-cell marginal moments. Equality of these moments does not assert equality of the laws.

Source: L. He, J. Davila-Velderrain, T. S. Sumida, D. A. Hafler, M. Kellis and
A. M. Kulminski, "NEBULA is a fast negative binomial mixed model for differential or
co-expression analysis of large-scale multi-subject single-cell data", Communications Biology
4, 629 (2021), Methods, "The model specification in NEBULA", equations (1)–(4),
https://doi.org/10.1038/s42003-021-02146-6. -/
public theorem_wanted nbgmm_overdispersion_decomposition
    (k : ℕ) (x β : Fin (k + 1) → ℝ) (lib s φ : ℝ)
    (hlib : 0 < lib) (hs : 0 < s) (hφ : 0 < φ)
    (κ : Kernel ℝ ℕ) [IsMarkovKernel κ]
    (hNB : ∀ w : ℝ, 0 < w → ∀ n : ℕ,
      let μ := lib * exp (∑ i, x i * β i) * w
      (κ w).real {n} =
        Gamma (φ + n) / (Gamma φ * (n.factorial : ℝ)) *
          (φ / (φ + μ)) ^ φ * (μ / (φ + μ)) ^ n) :
    let α := 1 / (exp s - 1)
    let rate := 1 / (exp (s / 2) * (exp s - 1))
    let γ := gammaMeasure α rate
    let ℓ := (gaussianReal 0 ⟨s, hs.le⟩).map exp
    let η := ∑ i, x i * β i
    let c := lib * exp η
    let ν := κ ∘ₘ γ
    let m := ∫ n : ℕ, (n : ℝ) ∂ν
    (∀ w : ℝ, 0 < w →
      (∫ n : ℕ, (n : ℝ) ∂κ w) = c * w ∧
        variance (fun n : ℕ => (n : ℝ)) (κ w) = c * w + (c * w) ^ 2 / φ) ∧
    ((∫ w, w ∂γ) = (∫ w, w ∂ℓ) ∧ (∫ w, w ∂γ) = exp (s / 2)) ∧
    (variance id γ = variance id ℓ ∧ variance id γ = exp s * (exp s - 1)) ∧
    m = lib * exp (η + s / 2) ∧
    variance (fun n : ℕ => (n : ℝ)) ν =
      m + m ^ 2 * (exp s - 1) + m ^ 2 * exp s / φ ∧
    variance (fun w => c * w) γ = m ^ 2 * (exp s - 1) ∧
    (∫ w, (c * w) ^ 2 / φ ∂γ) = m ^ 2 * exp s / φ

end WantedExt.Biology.NBGammaOverdispersionWanted
