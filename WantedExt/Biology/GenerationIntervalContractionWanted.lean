/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.EulerLotka
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.MeasureTheory.Measure.WithDensity

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace WantedExt.Biology.GenerationIntervalContractionWanted

/-- **Mean generation interval contraction under competing infectious contacts.**
For a fixed ordered pair in the general stochastic SIR model, `τ` is the positive
infectious-contact interval, with `∞` denoting no contact, and `transmission` is the event
that the first individual infects the second. On this event the generation interval `G`
equals `τ`. The function `S x` is the probability of escaping all competing contacts,
including importations, between the first individual's infection and time `x` later.

The source's escape-weighting mechanism is expressed by `hselection`: the unnormalized
contact-interval law on actual transmissions is the finite-contact law weighted by `S`.
This identity is required after marginalizing the random recovery period. Measurability,
positive conditioning probabilities and integrability make both conditional means finite.
Finite recovery almost surely alone does not imply integrability.

The observed mean is at most the intrinsic mean. Equality holds if the finite contact
interval is almost surely constant or there is no competition (`S = 1` almost surely on
finite contacts). Constancy only within recovery strata does not imply unconditional
equality, since transmission can change the distribution of recovery periods.

Global prevalence and rapid transmission within contact clusters supply global and local
competition, respectively. The source's discussion of fastest contraction and the effect
on estimates using a fixed generation or serial interval distribution is qualitative.
Generation laws can be used with
`MathlibExt.Biology.Epidemiology.EulerLotka.reproductionNumber`; no ordering of those
reproduction-number estimates follows from a mean comparison alone.

Source: E. Kenah, M. Lipsitch and J. M. Robins, "Generation interval contraction and epidemic
data analysis" (2007), Sections 2–3, Lemma 1,
https://doi.org/10.48550/arXiv.0706.2024. -/
theorem_wanted mean_generationInterval_le_mean_contactInterval
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (τ : Ω → ℝ≥0∞) (G : Ω → ℝ) (transmission : Set Ω) (S : ℝ → ℝ)
    (hτ : Measurable τ) (hτpos : ∀ᵐ ω ∂μ, 0 < τ ω)
    (htransmission : MeasurableSet transmission)
    (hfinite : transmission ⊆ {ω | τ ω < ∞})
    (hcfinite : 0 < μ {ω | τ ω < ∞}) (hctransmission : 0 < μ transmission)
    (hG : ∀ᵐ ω ∂μ.restrict transmission, G ω = (τ ω).toReal)
    (hS : Measurable S) (hSrange : ∀ x, 0 ≤ S x ∧ S x ≤ 1)
    (hSanti : AntitoneOn S (Set.Ioi 0))
    (hselection :
      Measure.map (fun ω => (τ ω).toReal) (μ.restrict transmission) =
        (Measure.map (fun ω => (τ ω).toReal) (μ.restrict {ω | τ ω < ∞})).withDensity
          (fun x => ENNReal.ofReal (S x)))
    (hcontactMean : Integrable (fun ω => (τ ω).toReal) μ[|{ω | τ ω < ∞}])
    (hgenerationMean : Integrable G μ[|transmission]) :
    (∫ ω, G ω ∂μ[|transmission]) ≤ ∫ ω, (τ ω).toReal ∂μ[|{ω | τ ω < ∞}] ∧
      ((∃ c : ℝ, ∀ᵐ ω ∂μ[|{ω | τ ω < ∞}], (τ ω).toReal = c) →
        (∫ ω, G ω ∂μ[|transmission]) = ∫ ω, (τ ω).toReal ∂μ[|{ω | τ ω < ∞}]) ∧
      ((∀ᵐ ω ∂μ[|{ω | τ ω < ∞}], S (τ ω).toReal = 1) →
        (∫ ω, G ω ∂μ[|transmission]) = ∫ ω, (τ ω).toReal ∂μ[|{ω | τ ω < ∞}])

end WantedExt.Biology.GenerationIntervalContractionWanted
