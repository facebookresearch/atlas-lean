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

/-! # Geometric intergap lengths under the neutral indel model -/

@[expose] public section

namespace WantedExt.Biology.GeometricIntergapLengthsWanted

open MeasureTheory ProbabilityTheory

/-- Number of homologous sites before the first indel at or after `start`, where
`X n ω = true` means an indel at site `n`. The value on paths with no subsequent
indel is zero; `geometric_intergap_lengths` states that these paths have probability zero. -/
noncomputable def intergapLength {Ω : Type*} (X : ℕ → Ω → Bool) (start : ℕ)
    (ω : Ω) : ℕ :=
  (hittingAfter (fun n => X (start + n)) {true} 0 ω).untopD 0

/-- The neutral-model intergap-length histogram `neutralHistogram C ρ ℓ = C * (1 - ρ) ^ ℓ` at
length `ℓ`, with scale `C` and per-site indel probability `ρ ∈ [0, 1]`; this prediction is
distinct from an observed histogram. -/
def neutralHistogram (C : ℝ) (ρ : unitInterval) (ℓ : ℕ) : ℝ :=
  C * (1 - (ρ : ℝ)) ^ ℓ

/-- The number of nucleotides in ungapped segments of a histogram `H`: `Σ_{ℓ ≥ 1} ℓ * H ℓ`
(a `tsum`, so `0` when the series is not summable). -/
noncomputable def ungappedMass (H : ℕ → ℝ) : ℝ :=
  ∑' ℓ : ℕ, if 1 ≤ ℓ then (ℓ : ℝ) * H ℓ else 0

/-- The summand of the numerator of `intergapExcess`: `ℓ * (H ℓ - C * (1 - ρ) ^ ℓ)` for
`ℓ ≥ ℓmin`, and `0` below the cutoff. -/
def weightedExcess (H : ℕ → ℝ) (C : ℝ) (ρ : unitInterval) (ℓmin ℓ : ℕ) : ℝ :=
  if ℓmin ≤ ℓ then (ℓ : ℝ) * (H ℓ - neutralHistogram C ρ ℓ) else 0

/-- Net length-weighted excess of a histogram `H` over the neutral prediction
`C * (1 - ρ) ^ ℓ` at lengths `ℓ ≥ ℓmin`, divided by `ungappedMass H`: the statistic σ of
Lunter, Ponting and Hein (2006), which uses `ℓmin = 20` for human–mouse alignments. The value
is totalized: `0` when a series is not summable or `ungappedMass H = 0`. -/
noncomputable def intergapExcess (H : ℕ → ℝ) (C : ℝ) (ρ : unitInterval)
    (ℓmin : ℕ) : ℝ :=
  (∑' ℓ : ℕ, weightedExcess H C ρ ℓmin ℓ) / ungappedMass H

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
