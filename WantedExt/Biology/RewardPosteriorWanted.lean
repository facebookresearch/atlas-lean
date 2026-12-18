/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Neuroscience.SynapticSampling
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
For parameters $\theta \in \mathbb{R}^K$, let $\rho_\theta$ be a probability law on reward
trajectories $\omega$, with reward $r_\omega(\tau)$ at time $\tau$, and let $\tau_e > 0$ be the
discount time constant. Assume that for each $\theta$ and $\rho_\theta$-almost every $\omega$ the
function $\tau \mapsto e^{-\tau/\tau_e}\, r_\omega(\tau)$ is integrable on $(0, \infty)$, that the
discounted return $R(\omega) = \int_0^\infty e^{-\tau/\tau_e}\, r_\omega(\tau)\, d\tau$ is
$\rho_\theta$-integrable, and that the expected discounted reward
$V(\theta) = \int R\, d\rho_\theta$ is positive. Let the structural prior $p_S$ be integrable with
$\int p_S = 1$, and let $Z_V > 0$ with $V(\theta) \le Z_V$ for all $\theta$. Then the binary goal
likelihood $p_N(1 \mid \theta) = V(\theta)/Z_V$ lies in $(0, 1]$ and
$p_N(0 \mid \theta) = 1 - V(\theta)/Z_V$ lies in $[0, 1]$, with sum $1$.

Assume further that $p_S V$ is strictly positive, integrable and $C^2$, and that the learning rate
$\beta$ and the temperature $T$ are positive. Then $\int p_S V > 0$, and the posterior
$q(\theta) = p_S(\theta) V(\theta) / \int p_S(\eta) V(\eta)\, d\eta$ is the posterior of the joint
density $p_S(\theta)\, p_N(1 \mid \theta)$ at the goal $1$ (the scale $Z_V$ cancels) and is
integrable with integral $1$. Provided $q^{1/T}$ is integrable, which is automatic at $T = 1$, the
normalizer $Z = \int q^{1/T}$ is positive, and any conservative continuous-path Markov realization
of the diffusion with drift $\beta\, \partial_i \log q$ and diagonal covariance $2 \beta T$ has the
tempered posterior law, with density $q^{1/T} / Z$, as an invariant probability law of every
transition kernel and as its only invariant probability law. At $T = 1$, $Z = 1$ and the tempered
density is $q$.

The dynamics is the martingale problem `IsSamplingDynamics` with prior $q$, unit likelihood and
constant speed $b \equiv \beta$; its drift is $\beta\, \partial_i \log (p_S V)$, and it is also that
martingale problem for the joint density $p_S V / Z_V$ with unit likelihood. When $p_S$ and $V$ are
differentiable, it is that martingale problem for the prior $p_S$ and the likelihood $p_N$ at the
goal $1$, with drift $\beta (\partial_i \log p_S + \partial_i \log V)$. Parameter and time integrals
use Lebesgue measure, and the time integral is over $(0, \infty)$.

Source: D. Kappel, R. Legenstein, S. Habenschuss, M. Hsieh and W. Maass, "A dynamic connectome
supports the emergence of stable computational function of neural circuits through reward-based
learning", eNeuro 5 (2018), ENEURO.0301-17.2018, Materials and Methods, equations (6)–(11),
Theorem 1 and Eq. (15), https://doi.org/10.1523/ENEURO.0301-17.2018, PMCID: PMC5913731.

Source: C. W. Gardiner, Handbook of Stochastic Methods, third edition, Springer (2004), Section 3.7.
-/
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
