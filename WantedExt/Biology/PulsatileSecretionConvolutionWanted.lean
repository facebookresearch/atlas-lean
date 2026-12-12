/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

namespace WantedExt.Biology.PulsatileSecretionConvolutionWanted

open MeasureTheory
open scoped BigOperators

/-- The convolution model of pulsatile hormone secretion: construct secretion `S` and
serum concentration `C` (the first and second returned functions) for nonnegative times.
Secretion is a positive basal rate plus finitely many Gaussian bursts with positive heights
and a common positive standard deviation. `K = 0` is allowed; burst times have no ordering,
distinctness or sign restriction. Heights are peak amplitudes, without density normalization.
Elimination is either a single exponential with positive half-life or a mixture of two such
exponentials, with second-component fraction in the closed interval `[0, 1]`.

The initial concentration is `C₀`, and `C(t)` is the causal integral of `S(z) * E(t - z)` plus
`C(0) * E(t)`. The initial term accounts for hormone present at the first sample. It is exact
for one-compartment elimination; for two compartments it assumes that all initial hormone
came from one instantaneous secretion event at time zero, with component amounts
`(1 - f₂) * C₀` and `f₂ * C₀`. Interval integrability records the ordinary finite-interval
integrability of these continuous formulas. Finiteness and the stated parameter domains
are the model conditions adopted here.

Deconvolution estimates burst times, heights and elimination parameters from sampled
concentrations; no uniqueness or identifiability claim is made.

Source: M. L. Johnson, L. Pipes, P. P. Veldhuis, L. S. Farhy, D. G. Boyd and W. S. Evans,
"AutoDecon, a deconvolution algorithm for identification and characterization of luteinizing
hormone secretory bursts: Description and validation using synthetic data", Analytical
Biochemistry 381(1) (2008), 8–17, https://doi.org/10.1016/j.ab.2008.07.001.
Accepted manuscript, Methods, "A. Review of the deconvolution method", equations 1–4,
event-height description, basal-rate positivity, Gaussian approximation and initial-term
remark: https://pmc.ncbi.nlm.nih.gov/articles/PMC2557553/. -/
public def_wanted convolutionModel (K : ℕ) (S₀ secretionSD C₀ : ℝ)
    (PP H : Fin K → ℝ) (hS₀ : 0 < S₀) (hH : ∀ k, 0 < H k)
    (hSD : 0 < secretionSD) (E : ℝ → ℝ)
    (hE :
      (∃ HL : ℝ, 0 < HL ∧
        ∀ s : ℝ, 0 ≤ s → E s = Real.exp (-Real.log 2 * s / HL)) ∨
      (∃ HL₁ HL₂ f₂ : ℝ, 0 < HL₁ ∧ 0 < HL₂ ∧ 0 ≤ f₂ ∧ f₂ ≤ 1 ∧
        ∀ s : ℝ, 0 ≤ s →
          E s = (1 - f₂) * Real.exp (-Real.log 2 * s / HL₁) +
            f₂ * Real.exp (-Real.log 2 * s / HL₂))) :
    { model : (ℝ → ℝ) × (ℝ → ℝ) //
      (∀ t : ℝ, 0 ≤ t →
        model.1 t = S₀ + ∑ k : Fin K,
          H k * Real.exp (-(1 / 2 : ℝ) * ((t - PP k) / secretionSD) ^ 2)) ∧
      model.2 0 = C₀ ∧
      (∀ t : ℝ, 0 ≤ t → IntervalIntegrable (fun z => model.1 z * E (t - z)) volume 0 t) ∧
      (∀ t : ℝ, 0 ≤ t →
        model.2 t = (∫ z in (0 : ℝ)..t, model.1 z * E (t - z)) + model.2 0 * E t) }

end WantedExt.Biology.PulsatileSecretionConvolutionWanted
