/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.Logistic
public import Domains.Biology.Epidemiology.EulerLotka
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Probability.Independence.Basic

/-! # Two-variant logistic replacement and the selection coefficient -/

@[expose] public section

namespace WantedExt.Biology.TwoVariantLogisticWanted

open MeasureTheory ProbabilityTheory
open MathlibExt.Biology.Dynamics.Logistic
open MathlibExt.Biology.Epidemiology.EulerLotka

/-- Derived-variant prevalence under wild-type growth `r` and derived growth `r * (1 + s)`.
The initial wild-type and derived abundances are `N_D` and `N_G`, respectively. -/
noncomputable def derivedFrequency (N_D N_G r s t : ℝ) : ℝ :=
  N_G * Real.exp (r * (1 + s) * t) /
    (N_G * Real.exp (r * (1 + s) * t) + N_D * Real.exp (r * t))

/-- Bernoulli logistic-regression log-likelihood with slope `ρ`, intercept `a`, fixed sampling
times, and genotypes encoded by `true` for the derived variant and `false` for the wild type. -/
noncomputable def regressionLogLikelihood {n : ℕ} (ρ a : ℝ)
    (times : Fin n → ℝ) (y : Fin n → Bool) : ℝ :=
  ∑ i, ((if y i then 1 else 0) * Real.log (Real.sigmoid (a + ρ * times i)) +
    (1 - (if y i then 1 else 0)) * Real.log (1 - Real.sigmoid (a + ρ * times i)))

/-- Positive initial abundances with exponential growth rates `r` and `r * (1 + s)` give a
logistic derived-variant frequency with capacity one, initial frequency `N_G / (N_G + N_D)`,
and slope `ρ = r * s`. Frequencies stay strictly between zero and one, their log-odds are
affine in time, and changing the reference time changes only the intercept.

For a finite collection of measurable, independent genotype samples at fixed times, with
derived-variant sampling probability equal to prevalence, the log of the joint observation
probability is the displayed Bernoulli sum and the logistic-regression log-likelihood.
Independence is an explicit sampling-model assumption needed for the joint likelihood.

Frequency trajectories identify `ρ`, while distinct pairs `(r, s)` can give the same
trajectory. Recovering `s = ρ / r` uses an externally supplied nonzero `r`. For a supplied
profile-likelihood interval `Iρ` and plausible external growth-rate range `Ir`, the compatible
selection coefficients are all quotients `ρ' / r'` with `ρ' ∈ Iρ`, `r' ∈ Ir`, and `r' ≠ 0`.
This is a projection of the supplied uncertainty sets, without a confidence-coverage claim.

The reproduction number is governed by Euler–Lotka when the generation-interval law is a
probability measure with a finite exponential moment at `-r`. An exponential interval of
mean `τ > 0` gives `R = 1 + r * τ` when `-1 < r * τ`; a fixed interval with the same mean
gives `R = exp (r * τ)`, a different value when `r ≠ 0`. Thus the mean alone does not determine
the conversion. No sign restriction is imposed on the real growth rates or on `s`.

Sources: E. Volz, V. Hill, J. T. McCrone et al., "Evaluating the effects of SARS-CoV-2 spike
mutation D614G on transmissibility and pathogenicity", Cell 184 (2021), 64–75, Methods
("Logistic growth model") and Table 1, https://doi.org/10.1016/j.cell.2020.11.020;
J. Wallinga and M. Lipsitch, "How generation intervals shape the relationship between growth
rates and reproductive numbers", Proc. R. Soc. B 274 (2007), 599–604, equations 2.9 and 3.1. -/
public theorem_wanted two_variant_logistic_replacement (N_D N_G r s : ℝ)
    (hD : 0 < N_D) (hG : 0 < N_G) :
    (∀ t : ℝ,
      0 < derivedFrequency N_D N_G r s t ∧
      derivedFrequency N_D N_G r s t < 1 ∧
      derivedFrequency N_D N_G r s t =
        1 / (1 + (N_D / N_G) * Real.exp (-(r * s) * t)) ∧
      derivedFrequency N_D N_G r s t =
        logistic (r * s) 1 (N_G / (N_G + N_D)) t ∧
      Real.log (derivedFrequency N_D N_G r s t /
        (1 - derivedFrequency N_D N_G r s t)) = Real.log (N_G / N_D) + (r * s) * t ∧
      derivedFrequency N_D N_G r s t = Real.sigmoid (Real.log (N_G / N_D) + (r * s) * t)) ∧
    (∀ t₀ t : ℝ, derivedFrequency N_D N_G r s t =
      logistic (r * s) 1 (derivedFrequency N_D N_G r s t₀) (t - t₀)) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (n : ℕ) (times : Fin n → ℝ) (Y : Fin n → Ω → Bool)
      (hMeas : ∀ i, Measurable (Y i)) (hIndep : iIndepFun Y μ)
      (hSample : ∀ i, μ.real {ω | Y i ω = true} = derivedFrequency N_D N_G r s (times i)),
      ∀ y : Fin n → Bool,
        0 < μ.real {ω | ∀ i, Y i ω = y i} ∧
        Real.log (μ.real {ω | ∀ i, Y i ω = y i}) =
          (∑ i, ((if y i then 1 else 0) * Real.log (derivedFrequency N_D N_G r s (times i)) +
            (1 - (if y i then 1 else 0)) *
              Real.log (1 - derivedFrequency N_D N_G r s (times i)))) ∧
        ∀ t₀ : ℝ, Real.log (μ.real {ω | ∀ i, Y i ω = y i}) =
          regressionLogLikelihood (r * s)
            (Real.log (derivedFrequency N_D N_G r s t₀ /
              (1 - derivedFrequency N_D N_G r s t₀))) (fun i => times i - t₀) y) ∧
    (∀ r' s' : ℝ,
      (derivedFrequency N_D N_G r s = derivedFrequency N_D N_G r' s' ↔ r * s = r' * s')) ∧
    (∃ r' s' : ℝ, (r' ≠ r ∨ s' ≠ s) ∧
      derivedFrequency N_D N_G r s = derivedFrequency N_D N_G r' s') ∧
    (∀ (hr : r ≠ 0) (ρ : ℝ), (ρ = r * s ↔ s = ρ / r)) ∧
    (∀ Iρ Ir : Set ℝ,
      {s' : ℝ | ∃ r' ∈ Ir, r' ≠ 0 ∧ r' * s' ∈ Iρ} =
        {s' : ℝ | ∃ ρ' ∈ Iρ, ∃ r' ∈ Ir, r' ≠ 0 ∧ s' = ρ' / r'}) ∧
    (∀ (g : Measure ℝ) [IsProbabilityMeasure g] (R : ℝ)
      (hint : Integrable (fun a : ℝ => Real.exp (-r * a)) g),
      ((∀ t : ℝ, Real.exp (r * t) = R * ∫ a, Real.exp (r * (t - a)) ∂g) ↔
        R = reproductionNumber g r)) ∧
    (∀ (τ : ℝ) (hτ : 0 < τ) (hrτ : -1 < r * τ),
      (∫ a : ℝ, a ∂expMeasure τ⁻¹) = τ ∧
      (∫ a : ℝ, a ∂Measure.dirac τ) = τ ∧
      reproductionNumber (expMeasure τ⁻¹) r = 1 + r * τ ∧
      reproductionNumber (Measure.dirac τ) r = Real.exp (r * τ) ∧
      (r ≠ 0 → reproductionNumber (expMeasure τ⁻¹) r ≠
        reproductionNumber (Measure.dirac τ) r))

end WantedExt.Biology.TwoVariantLogisticWanted
