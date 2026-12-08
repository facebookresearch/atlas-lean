/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.GeneticPseudoLikelihood
public import MathlibExt.Analysis.SpecialFunctions.Gamma.AscPochhammer
public import MathlibExt.Probability.Distributions.Gamma
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Moments.Variance

/-!
# Transmission divergence as a mixed Poisson count
-/

@[expose] public section

namespace WantedExt.Biology.TransmissionDivergenceMixedPoissonWanted

open MeasureTheory ProbabilityTheory

/-- The mixed-Poisson law of the transmission divergence: the generation-time law `W` mixed over
the Poisson kernel `g ↦ Poisson(L * M * g)`, with genome length `L` and per-site per-day
mutation rate `M`.
The theorem `transmission_divergence_mixed_poisson` states that it is the marginal law of
`K` when `K | G ~ Poisson(L * M * G)` and `G ~ W`. -/
noncomputable def transmissionDivergenceLaw (W : Measure ℝ) (L M : ℝ) : Measure ℕ :=
  W.bind fun g => poissonMeasure (Real.toNNReal (L * M * g))

/-- **Transmission divergence as a mixed Poisson count.** Let `K` be the transmission divergence
of a transmission pair: the number of mutations separating the pathogen genomes sampled from
the infector and the infectee, counted as mutation events (infinite-sites model), not as a
Hamming distance over a finite alignment. Under a model with complete transmission bottleneck
and no within-host diversity, mutations accumulate between the infections of the two cases as a
Poisson process of daily rate `L * M`, with genome length `L` and per-site per-day mutation
rate `M`, while the infection-to-infection time `G` has the generation-time distribution `W`,
so `K | G ~ Poisson(L * M * G)`. Then `K` is a mixed Poisson count with

  `E K = L * M * E G`,
  `Var K = L * M * E G + (L * M)^2 * Var G`,
  `Pr{K = 0} = E e^{-L * M * G}`.

If `G` is gamma with mean `m` and standard deviation `s`, then
`Pr{K = 0} = (1 + L * M * s^2 / m)^{-m^2 / s^2}`.

With within-host diversity, the total within-host coalescent time `C` (summed over both hosts)
is added to the mixing distribution: `Kwh | (G + C) ~ Poisson(L * M * (G + C))`.
The resulting count has the same mean and variance formulas with `G + C` in place of `G`, a
mean at least `E K`, a probability of zero at most `Pr{K = 0}`, and a tail at least as heavy
(`Pr{K ≥ n} ≤ Pr{Kwh ≥ n}` for every `n`).

The conditional law is stated with `condDistrib`; the marginal Poisson mixture law
`transmissionDivergenceLaw W L M` is a derived conclusion. Generation times are nonnegative
almost surely and have finite first two moments (the source's mean `m` and standard deviation
`s`); the gamma case uses shape `m^2 / s^2` and rate `m / s^2`, whose Laplace transform is
supplied by `ProbabilityTheory.mgf_gammaMeasure_of_lt`.

Source: F. Campbell, C. Strang, N. Ferguson, A. Cori and T. Jombart, "When are pathogen
genome sequences informative of transmission events?", PLoS Pathogens 14 (2018), e1006885,
https://doi.org/10.1371/journal.ppat.1006885, for the model (Materials and methods,
"Estimating transmission divergence from simulated outbreaks": mutations accumulate between
the infections of a primary and a secondary case at a daily rate `L * M`, within-host
diversity is negligible and the bottleneck is complete) and for the observation that
transmission divergence "appears to follow a mixed Poisson distribution, with the mixing
distribution of the Poisson rate determined by variation in the generation-, sampling- and
coalescent times" (Results, "Transmission divergence"). The source does not print the
moment, zero-class, gamma or comparison formulas above; they follow from that model. -/
theorem_wanted transmission_divergence_mixed_poisson
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (K : Ω → ℕ) (G : Ω → ℝ)
    (W : Measure ℝ) [IsProbabilityMeasure W]
    (L M : ℝ)
    (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hK : Measurable K)
    (hG : Measurable G)
    (hW : ∀ᵐ g ∂W, 0 ≤ g)
    (hGlaw : HasLaw G W P)
    (hKcond : ⇑(condDistrib K G P) =ᵐ[P.map G]
      fun g : ℝ => poissonMeasure (Real.toNNReal (L * M * g)))
    (hGint : Integrable G P)
    (hG2 : MemLp G 2 P) :
    let c := L * M
    HasLaw K (transmissionDivergenceLaw W L M) P ∧
    Integrable (fun ω => (K ω : ℝ)) P ∧
    MemLp (fun ω => (K ω : ℝ)) 2 P ∧
    (∫ ω, (K ω : ℝ) ∂P) = c * (∫ ω, G ω ∂P) ∧
    variance (fun ω => (K ω : ℝ)) P =
      c * (∫ ω, G ω ∂P) + c ^ 2 * variance G P ∧
    P.real {ω | K ω = 0} = ∫ ω, Real.exp (-(c * G ω)) ∂P ∧
    (∀ m s : ℝ, 0 < m → 0 < s → W = gammaMeasure (m ^ 2 / s ^ 2) (m / s ^ 2) →
      P.real {ω | K ω = 0} = (1 + c * s ^ 2 / m) ^ (-(m ^ 2 / s ^ 2))) ∧
    ∀ (C : Ω → ℝ) (Kwh : Ω → ℕ),
      Measurable C → Measurable Kwh →
      (∀ᵐ ω ∂P, 0 ≤ C ω) →
      Integrable (fun ω => G ω + C ω) P →
      MemLp (fun ω => G ω + C ω) 2 P →
      (⇑(condDistrib Kwh (fun ω => G ω + C ω) P) =ᵐ[P.map (fun ω => G ω + C ω)]
        fun g : ℝ => poissonMeasure (Real.toNNReal (c * g))) →
      Integrable (fun ω => (Kwh ω : ℝ)) P ∧
      MemLp (fun ω => (Kwh ω : ℝ)) 2 P ∧
      (∫ ω, (Kwh ω : ℝ) ∂P) = c * (∫ ω, (G ω + C ω) ∂P) ∧
      variance (fun ω => (Kwh ω : ℝ)) P =
        c * (∫ ω, (G ω + C ω) ∂P) + c ^ 2 * variance (fun ω => G ω + C ω) P ∧
      (∫ ω, (K ω : ℝ) ∂P) ≤ (∫ ω, (Kwh ω : ℝ) ∂P) ∧
      P.real {ω | Kwh ω = 0} ≤ P.real {ω | K ω = 0} ∧
      ∀ n : ℕ, P.real {ω | n ≤ K ω} ≤ P.real {ω | n ≤ Kwh ω}

end WantedExt.Biology.TransmissionDivergenceMixedPoissonWanted
