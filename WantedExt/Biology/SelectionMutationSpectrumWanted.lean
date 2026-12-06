/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.Diffusion.SelectionMutationStationary
public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

@[expose] public section

namespace WantedExt.Biology.SelectionMutationSpectrumWanted

open MeasureTheory ProbabilityTheory
open MathlibExt.Biology.PopulationGenetics.Diffusion

/-- Kummer's confluent hypergeometric function `₁F₁(a; b; z)` for real arguments,
obtained from Mathlib's regularized function by restoring the factor `Γ(b)`.
The result below uses only `b > 0`. -/
noncomputable def kummer (a b z : ℝ) : ℝ :=
  (Complex.Gamma (b : ℂ) * Complex.regularizedHGFun {(a : ℂ)} {(b : ℂ)} (z : ℂ)).re

/-- The stationary frequency law of `U`, with density proportional to
`exp (γ * x) * x ^ (β - 1) * (1 - x) ^ (α - 1)` on the unit interval.
The speed-density convention requires selection `γ / 2` and shapes `β, α`;
its factor of two cancels against `selectionMutationPartition`.
The intended parameter domain is `α, β > 0`, with arbitrary real `γ`. -/
noncomputable def stationaryLaw (α β γ : ℝ) : Measure unitInterval :=
  volume.withDensity (fun x => ENNReal.ofReal
    (selectionMutationSpeedDensity (γ / 2) β α x /
      selectionMutationPartition (γ / 2) β α))

/-- Sample `n` chromosomes conditionally independently given the frequency of `U`.
Mixing the binomial count law against `stationaryLaw` gives the sample count law. -/
noncomputable def sampleLaw (α β γ : ℝ) (n : ℕ) : Measure ℕ :=
  (stationaryLaw α β γ).bind (binomial n)

/-- The proposed closed form for the probability of `k` copies of `U`.
Rising factorials are evaluated Pochhammer polynomials. -/
noncomputable def spectrumFormula (α β γ : ℝ) (n k : ℕ) : ℝ :=
  (n.choose k : ℝ) *
    (kummer (β + k) (α + β + n) γ *
      (ascPochhammer ℝ k).eval β * (ascPochhammer ℝ (n - k)).eval α) /
    (kummer β (α + β) γ * (ascPochhammer ℝ n).eval (α + β))

/-- **Sample frequency spectrum under selection–mutation balance.** In a randomly
mating diploid population of constant effective size `Nₑ`, let `μ` be the rate
`U → M`, `ν` the rate `M → U`, and `s` the signed semidominant selection coefficient
favoring `U` when positive. Substitute `α = 4 * Nₑ * μ`, `β = 4 * Nₑ * ν`, and
`γ = 4 * Nₑ * s`. For positive mutation shapes, binomial sampling from Wright's
stationary frequency law has the stated hypergeometric spectrum for every real
`γ`, including negative selection while still counting `U`.

Relabeling the states replaces `(α, β, γ)` by `(β, α, -γ)` and complements the
count; swapping mutation shapes alone does not implement this relabeling.
For finitely many independent loci, the probability of the observed, labeled
count vector is the product of the class probabilities raised to their observed
multiplicities, including both fixed classes `0` and `n`. `HasLaw` supplies the
measurability and common distribution of the locus counts. This is the likelihood
of the labeled observations, without a multinomial coefficient.

Source: A. Muyle, J. Ross-Ibarra and D. K. Seymour, "Gene body methylation is under
selection in Arabidopsis thaliana", Genetics (2021), Methods, "Estimation of
selection using the site frequency spectrum", equations (2)–(3),
https://doi.org/10.1093/genetics/iyab061. -/
public theorem_wanted sample_frequency_spectrum (α β γ : ℝ) (n : ℕ)
    (hα : 0 < α) (hβ : 0 < β) :
    IsProbabilityMeasure (stationaryLaw α β γ) ∧
    IsProbabilityMeasure (sampleLaw α β γ n) ∧
    (∀ k : ℕ, k ≤ n →
      (sampleLaw α β γ n).real {k} = spectrumFormula α β γ n k ∧
      (sampleLaw α β γ n).real {k} = (sampleLaw β α (-γ) n).real {n - k} ∧
      (sampleLaw β α (-γ) n).real {n - k} = spectrumFormula β α (-γ) n (n - k)) ∧
    (∀ (ℓ : ℕ) (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω)
        [IsProbabilityMeasure P] (K : Fin ℓ → Ω → ℕ)
        (observed : Fin ℓ → Fin (n + 1)) (d : Fin (n + 1) → ℕ),
      iIndepFun K P →
      (∀ i, HasLaw (K i) (sampleLaw α β γ n) P) →
      (∀ k, (Finset.univ.filter (fun i => observed i = k)).card = d k) →
      P.real {ω | ∀ i, K i ω = (observed i : ℕ)} =
        ∏ k : Fin (n + 1), ((sampleLaw α β γ n).real {k.val}) ^ d k)

end WantedExt.Biology.SelectionMutationSpectrumWanted
