/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Process.HittingTime
public import Mathlib.Probability.ConditionalProbability
public import Domains.Biology.PopulationGenetics.GeometricIntergapLengths

/-! # Geometric intergap lengths under the neutral indel model -/

@[expose] public section

namespace WantedExt.Biology.GeometricIntergapLengthsWanted

open MeasureTheory ProbabilityTheory

/-- Independent measurable indel indicators with the same positive probability `ρ`
give geometric intergap lengths, with survival probability `p = 1 - ρ`. This holds
both from each fixed starting site and after conditioning on an indel immediately
before it. Indel lengths and insertion/deletion labels impose no further hypotheses.
Mathlib's geometric parameter is the indel probability, not the survival probability.
The zero-rate infinite-waiting case is excluded; rate one is permitted for the law
and means, while log-linearity requires `ρ < 1` and a positive fitted scale.

The mean number of intervening homologous sites is `(1 - ρ) / ρ`; counting the next
indel as well gives mean distance `1 / ρ`, so the counting offset is exactly one.
The neutral prediction is a scaled probability histogram and is log-linear.
For nonnegative observed counts with summable length-weighted counts and positive
total mass, the excess numerator is summable at every cutoff and its denominator
counts all positive lengths. For `ρ < 1` the exact neutral prediction has positive mass and
zero excess at every cutoff.
Finite mixtures with nonnegative weights, not all zero, and rates in `(0, 1)` are
log-convex: `f (ℓ + 1) ^ 2 ≤ f ℓ * f (ℓ + 2)`. Mixture weights need not be normalized,
and mixture parameters are quantified independently of the single-rate model.

Source: G. Lunter, C. P. Ponting and J. Hein, "Genome-wide identification of human
functional DNA using a neutral indel model" (2006), Results, "The Neutral Indel
Model" and "Accounting for Indel Rate Variation", and Materials and Methods,
"Intergap length histograms", https://doi.org/10.1371/journal.pcbi.0020005. -/
theorem_wanted geometric_intergap_lengths {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → Bool)
    (ρ : unitInterval) (hρ : 0 < (ρ : ℝ)) (C : ℝ) (hC : 0 < C)
    (hmeas : ∀ n : ℕ, Measurable (X n)) (hindep : iIndepFun X P)
    (hrate : ∀ n : ℕ, P.real {ω | X n ω = true} = (ρ : ℝ)) :
    (∀ start : ℕ, ∀ᵐ ω ∂P,
      hittingAfter (fun n => X (start + n)) {true} 0 ω ≠ ⊤) ∧
    (∀ start : ℕ, HasLaw (intergapLength X start) (geometricMeasure ρ) P) ∧
    (∀ n : ℕ, HasLaw (intergapLength X (n + 1)) (geometricMeasure ρ)
      (cond P {ω | X n ω = true})) ∧
    (∀ start ℓ : ℕ,
      P.real {ω | intergapLength X start ω = ℓ} = (ρ : ℝ) * (1 - (ρ : ℝ)) ^ ℓ) ∧
    (∀ start : ℕ,
      Integrable (fun ω => (intergapLength X start ω : ℝ)) P ∧
      Integrable (fun ω => (intergapLength X start ω : ℝ) + 1) P ∧
      (∫ ω, (intergapLength X start ω : ℝ) ∂P) = (1 - (ρ : ℝ)) / (ρ : ℝ) ∧
      (∫ ω, (intergapLength X start ω : ℝ) + 1 ∂P) = 1 / (ρ : ℝ)) ∧
    (∀ start ℓ : ℕ, neutralHistogram C ρ ℓ =
      (C / (ρ : ℝ)) * P.real {ω | intergapLength X start ω = ℓ}) ∧
    ((ρ : ℝ) < 1 → ∀ ℓ : ℕ,
      0 < neutralHistogram C ρ ℓ ∧
      Real.log (neutralHistogram C ρ ℓ) =
        Real.log C + (ℓ : ℝ) * Real.log (1 - (ρ : ℝ))) ∧
    (∀ (H : ℕ → ℝ) (ℓmin : ℕ), (∀ ℓ : ℕ, 0 ≤ H ℓ) →
      Summable (fun ℓ : ℕ => (ℓ : ℝ) * H ℓ) →
      0 < (∑' ℓ : ℕ, (ℓ : ℝ) * H ℓ) →
      Summable (weightedExcess H C ρ ℓmin) ∧
      ungappedMass H = (∑' ℓ : ℕ, (ℓ : ℝ) * H ℓ) ∧ 0 < ungappedMass H) ∧
    ((ρ : ℝ) < 1 →
      0 < ungappedMass (neutralHistogram C ρ) ∧
      ∀ ℓmin : ℕ, intergapExcess (neutralHistogram C ρ) C ρ ℓmin = 0) ∧
    (∀ (m : ℕ) (w r : Fin m → ℝ), (∀ i, 0 ≤ w i) →
      (∃ i, 0 < w i) → (∀ i, 0 < r i ∧ r i < 1) →
      let f : ℕ → ℝ := fun ℓ => ∑ i : Fin m, w i * r i * (1 - r i) ^ ℓ
      ∀ ℓ : ℕ, f (ℓ + 1) ^ 2 ≤ f ℓ * f (ℓ + 2))

end WantedExt.Biology.GeometricIntergapLengthsWanted
