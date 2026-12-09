/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import WantedExt.Biology.SynapticSamplingWanted
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

namespace WantedExt.Biology.RewardPosteriorWanted

open MeasureTheory ProbabilityTheory
open WantedExt.Biology.SynapticSamplingWanted
open scoped ENNReal NNReal ProbabilityTheory

def functionalSynapses {K : ℕ} (θ : Parameters K) : Set (Fin K) :=
  {i | 0 < θ i}

noncomputable def rewardLikelihood {K : ℕ} (V : Parameters K → ℝ) (ZV : ℝ)
    (goal : Bool) (θ : Parameters K) : ℝ :=
  if goal then V θ / ZV else 1 - V θ / ZV

noncomputable def rewardJoint {K : ℕ} (prior V : Parameters K → ℝ) (ZV : ℝ)
    (goal : Bool) (θ : Parameters K) : ℝ :=
  prior θ * rewardLikelihood V ZV goal θ

noncomputable def rewardPosterior {K : ℕ} (prior V : Parameters K → ℝ) :
    Parameters K → ℝ :=
  posterior (fun (_ : Unit) θ => prior θ * V θ) ()

/-- **Tempered reward posterior is the stationary law of synaptic sampling.**
For parameters in `ℝ^K`, a normalized structural prior `prior` and positive finite
expected discounted reward `V`, the binary goal likelihood is `V θ / ZV`, with
`ZV > 0` and `V θ ≤ ZV`. The posterior is
`q θ = prior θ * V θ / ∫ η, prior η * V η`; the likelihood scale cancels.
If `prior * V` is strictly positive, integrable and `C²`, `β > 0`, and `T > 0`,
then any conservative continuous-path Markov realization of the diffusion with
drift `β ∂ᵢ log q` and diagonal covariance `2 β T` has the normalized tempered
posterior as its unique stationary probability law, provided `q^(1/T)` is
integrable. This integrability is automatic at `T = 1`, when the density is `q`.

The dynamics is specified by the existing martingale problem `IsSamplingDynamics`,
using `q` as the prior, unit likelihood and constant speed `b ≡ β`. It is also
that martingale problem for the positive goal joint density. When `prior` and
`V` are differentiable, it is the same dynamics with structural prior and binary
reward likelihood, with drift `β (∂ᵢ log prior + ∂ᵢ log V)`.
Only the product is required to be `C²`; factor differentiability is a conditional
refinement. Reward trajectories are measurable-space outcomes with probability
laws; their discounted returns and expectations are integrable. Parameter and
time integrals use Lebesgue measure, and the time integral is over `(0, ∞)`.

Sources: D. Kappel, R. Legenstein, S. Habenschuss, M. Hsieh and W. Maass,
"A dynamic connectome supports the emergence of stable computational function of
neural circuits through reward-based learning", eNeuro 5 (2018),
ENEURO.0301-17.2018, Materials and Methods, equations (6)–(11), Theorem 1 and
Eq. (15), https://doi.org/10.1523/ENEURO.0301-17.2018, PMCID: PMC5913731;
C. W. Gardiner, Handbook of Stochastic Methods, third edition, Springer (2004),
Section 3.7. -/
public theorem_wanted reward_unique_stationary {K : ℕ} {Ω ΩR : Type*}
    [mΩ : MeasurableSpace Ω] [MeasurableSpace ΩR]
    (ρ : Parameters K → Measure ΩR) (r : ΩR → ℝ → ℝ)
    (hρ : ∀ θ, IsProbabilityMeasure (ρ θ))
    (τe : ℝ) (hτe : 0 < τe)
    (hdiscounted : ∀ θ, ∀ᵐ ω ∂ρ θ,
      IntegrableOn (fun τ => Real.exp (-τ / τe) * r ω τ) (Set.Ioi (0 : ℝ)))
    (hreturn : ∀ θ, Integrable
      (fun ω => ∫ τ in Set.Ioi (0 : ℝ), Real.exp (-τ / τe) * r ω τ) (ρ θ))
    (prior V : Parameters K → ℝ)
    (hV : ∀ θ, V θ =
      ∫ ω, (∫ τ in Set.Ioi (0 : ℝ), Real.exp (-τ / τe) * r ω τ) ∂ρ θ)
    (hVPos : ∀ θ, 0 < V θ)
    (hpriorIntegrable : Integrable prior) (hpriorIntegral : ∫ θ, prior θ = 1)
    (hproductPos : ∀ θ, 0 < prior θ * V θ)
    (hproductIntegrable : Integrable (fun θ => prior θ * V θ))
    (hproductSmooth : ContDiff ℝ 2 (fun θ => prior θ * V θ))
    (ZV : ℝ) (hZV : 0 < ZV) (hVBound : ∀ θ, V θ ≤ ZV)
    (β T : ℝ) (hβ : 0 < β) (hT : 0 < T)
    (hZ : T = 1 ∨ Integrable (fun θ => (rewardPosterior prior V θ) ^ (1 / T)))
    (P : Parameters K → Measure Ω) (F : Filtration ℝ≥0 mΩ)
    (X : ℝ≥0 → Ω → Parameters K) (κ : ℝ≥0 → Kernel (Parameters K) (Parameters K))
    (hdynamics : IsSamplingDynamics (rewardPosterior prior V)
      (fun (_ : Unit) (_ : Parameters K) => 1) () (fun _ => β) T P F X κ) :
    (∀ θ, 0 < rewardLikelihood V ZV true θ ∧
      rewardLikelihood V ZV true θ ≤ 1 ∧
      0 ≤ rewardLikelihood V ZV false θ ∧
      rewardLikelihood V ZV false θ ≤ 1 ∧
      rewardLikelihood V ZV true θ + rewardLikelihood V ZV false θ = 1) ∧
    (0 < ∫ θ, prior θ * V θ) ∧
    (posterior (rewardJoint prior V ZV) true = rewardPosterior prior V) ∧
    (Integrable (rewardPosterior prior V) ∧ (∫ θ, rewardPosterior prior V θ = 1)) ∧
    (Integrable (fun θ => (rewardPosterior prior V θ) ^ (1 / T)) ∧
      0 < normalizer (rewardPosterior prior V) T) ∧
    (IsSamplingDynamics (fun θ => rewardJoint prior V ZV true θ)
      (fun (_ : Unit) (_ : Parameters K) => 1) () (fun _ => β) T P F X κ ∧
      ∀ θ i, samplingDrift (rewardPosterior prior V)
        (fun (_ : Unit) (_ : Parameters K) => 1) () (fun _ => β) T θ i =
        β * lineDeriv ℝ (fun η => Real.log (prior η * V η)) θ (Pi.single i 1)) ∧
    (Differentiable ℝ prior → Differentiable ℝ V →
      IsSamplingDynamics prior (rewardLikelihood V ZV) true (fun _ => β) T P F X κ ∧
      ∀ θ i, samplingDrift prior (rewardLikelihood V ZV) true (fun _ => β) T θ i =
        β * (lineDeriv ℝ (fun η => Real.log (prior η)) θ (Pi.single i 1) +
          lineDeriv ℝ (fun η => Real.log (V η)) θ (Pi.single i 1))) ∧
    IsProbabilityMeasure (temperedLaw (rewardPosterior prior V) T) ∧
    (∀ t, (κ t).Invariant (temperedLaw (rewardPosterior prior V) T)) ∧
    (∀ μ : Measure (Parameters K), IsProbabilityMeasure μ →
      (∀ t, (κ t).Invariant μ) → μ = temperedLaw (rewardPosterior prior V) T) ∧
    (T = 1 → normalizer (rewardPosterior prior V) T = 1 ∧
      temperedDensity (rewardPosterior prior V) T = rewardPosterior prior V ∧
      temperedLaw (rewardPosterior prior V) T =
        volume.withDensity (fun θ => ENNReal.ofReal (rewardPosterior prior V θ)))

end WantedExt.Biology.RewardPosteriorWanted
