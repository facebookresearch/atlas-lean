/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Omics.HierarchicalCount

/-!
# Complete-data inference for SIR epidemics on adaptive contact networks

For a closed population with one initial infective, the complete event history of an SIR epidemic
on an adaptive contact network supplies eight independent rate/count pairs: infection, recovery,
three link-activation types, and three link-termination types. Between consecutive events the
numbers at risk are constant. Their count-time sums are the exposure times below.
-/

@[expose] public section

open MathlibExt.Biology.Omics.HierarchicalCount ProbabilityTheory
open scoped BigOperators

namespace WantedExt.Biology.AdaptiveContactNetworkSIRLikelihoodWanted

/-- The eight rate parameters of the adaptive-network SIR model. Healthy individuals are those
that are susceptible or recovered. -/
inductive Parameter where
  | infection
  | recovery
  | activationHH
  | activationHI
  | activationII
  | terminationHH
  | terminationHI
  | terminationII
  deriving DecidableEq

instance : Fintype Parameter where
  elems :=
    {.infection, .recovery, .activationHH, .activationHI, .activationII, .terminationHH,
      .terminationHI, .terminationII}
  complete q := by cases q <;> simp

/-- Complete event data reduced to the counts and piecewise-constant populations that determine
the rate-dependent likelihood. For interval `j`, `duration j` is its positive length; the remaining
fields are the values throughout that interval. The equation `population_eq` records that the
population is closed, and `infectionEvents` excludes the index case at time zero. The link bounds
say that every recorded link is one of the possible links of its type. -/
structure CompleteEventData (n : ℕ) where
  duration : Fin n → ℝ
  duration_pos : ∀ j, 0 < duration j
  population : ℕ
  healthy : Fin n → ℕ
  infectious : Fin n → ℕ
  population_eq : ∀ j, healthy j + infectious j = population
  susceptibleInfectiousLinks : Fin n → ℕ
  healthyHealthyLinks : Fin n → ℕ
  healthyInfectiousLinks : Fin n → ℕ
  infectiousInfectiousLinks : Fin n → ℕ
  susceptibleInfectiousLinks_le :
    ∀ j, susceptibleInfectiousLinks j ≤ healthy j * infectious j
  healthyHealthyLinks_le : ∀ j, healthyHealthyLinks j ≤ (healthy j).choose 2
  healthyInfectiousLinks_le :
    ∀ j, healthyInfectiousLinks j ≤ healthy j * infectious j
  infectiousInfectiousLinks_le :
    ∀ j, infectiousInfectiousLinks j ≤ (infectious j).choose 2
  infectionEvents : ℕ
  recoveryEvents : ℕ
  healthyHealthyActivations : ℕ
  healthyInfectiousActivations : ℕ
  infectiousInfectiousActivations : ℕ
  healthyHealthyTerminations : ℕ
  healthyInfectiousTerminations : ℕ
  infectiousInfectiousTerminations : ℕ

/-- A count-time exposure: the sum of each interval's eligible-unit count times its duration. -/
noncomputable def countExposure {n : ℕ} (eligible : Fin n → ℕ) (duration : Fin n → ℝ) : ℝ :=
  ∑ j, (eligible j : ℝ) * duration j

/-- The number of observed events governed by each rate. -/
def CompleteEventData.eventCount {n : ℕ} (D : CompleteEventData n) : Parameter → ℕ
  | .infection => D.infectionEvents
  | .recovery => D.recoveryEvents
  | .activationHH => D.healthyHealthyActivations
  | .activationHI => D.healthyInfectiousActivations
  | .activationII => D.infectiousInfectiousActivations
  | .terminationHH => D.healthyHealthyTerminations
  | .terminationHI => D.healthyInfectiousTerminations
  | .terminationII => D.infectiousInfectiousTerminations

/-- The exposure time for each rate. Activation exposure counts absent links of the relevant type;
termination exposure counts present links. -/
noncomputable def CompleteEventData.exposure {n : ℕ} (D : CompleteEventData n) : Parameter → ℝ
  | .infection => countExposure D.susceptibleInfectiousLinks D.duration
  | .recovery => countExposure D.infectious D.duration
  | .activationHH =>
      countExposure (fun j => (D.healthy j).choose 2 - D.healthyHealthyLinks j) D.duration
  | .activationHI =>
      countExposure (fun j => D.healthy j * D.infectious j - D.healthyInfectiousLinks j) D.duration
  | .activationII =>
      countExposure (fun j => (D.infectious j).choose 2 - D.infectiousInfectiousLinks j) D.duration
  | .terminationHH => countExposure D.healthyHealthyLinks D.duration
  | .terminationHI => countExposure D.healthyInfectiousLinks D.duration
  | .terminationII => countExposure D.infectiousInfectiousLinks D.duration

/-- The rate-dependent part of the complete-data likelihood. The omitted factor is the product of
the numbers of eligible individuals or links at the observed event times and is independent of the
eight rate parameters. -/
noncomputable def CompleteEventData.parameterKernel {n : ℕ} (D : CompleteEventData n)
    (θ : Parameter → ℝ) : ℝ :=
  ∏ q, θ q ^ D.eventCount q * Real.exp (-(θ q * D.exposure q))

/-- The event-count divided by exposure-time estimator for each rate. -/
noncomputable def CompleteEventData.mle {n : ℕ} (D : CompleteEventData n)
    (q : Parameter) : ℝ :=
  D.eventCount q / D.exposure q

/-- The joint posterior density obtained by normalizing the independent Gamma–Poisson factor for
each rate. `a q` and `b q` are the Gamma shape and rate hyperparameters. -/
noncomputable def CompleteEventData.posteriorDensity {n : ℕ} (D : CompleteEventData n)
    (a b θ : Parameter → ℝ) : ℝ :=
  ∏ q, poissonExposureLik (D.exposure q) (D.eventCount q) (θ q) *
    gammaPDFReal (a q) (b q) (θ q) / marginalLik (a q) (b q) (D.exposure q) (D.eventCount q)

/-- **Complete-data inference for an SIR epidemic on an adaptive contact network.** Suppose every
event is observed in a closed population that starts with one infective. Infection, recovery, and
the activation and termination of healthy–healthy, healthy–infectious, and
infectious–infectious links have the exposures defined above. When all eight exposures are
positive, each maximum-likelihood estimate is its event count divided by its exposure time. These
rates jointly maximize the complete-data likelihood over nonnegative rates.

Under independent Gamma priors with positive shapes `a` and rates `b`, the posterior rate
parameters remain independent. The posterior for parameter `q` is Gamma with shape
`a q + eventCount q` and rate `b q + exposure q`.

Source: F. Bu, A. E. Aiello, J. Xu and A. Volfovsky, "Likelihood-based Inference for Partially
Observed Epidemics on Dynamic Networks", arXiv:1910.04221 (2020), Theorems 3.1 and 3.2,
https://doi.org/10.48550/arXiv.1910.04221. -/
theorem_wanted completeDataInference {n : ℕ} (D : CompleteEventData n)
    (hexposure : ∀ q, 0 < D.exposure q) (a b : Parameter → ℝ)
    (ha : ∀ q, 0 < a q) (hb : ∀ q, 0 < b q) :
    (∀ q, 0 ≤ D.mle q) ∧
      (∀ θ : Parameter → ℝ, (∀ q, 0 ≤ θ q) → D.parameterKernel θ ≤ D.parameterKernel D.mle) ∧
      ∀ θ : Parameter → ℝ,
        D.posteriorDensity a b θ =
          ∏ q, gammaPDFReal (a q + D.eventCount q) (b q + D.exposure q) (θ q)

end WantedExt.Biology.AdaptiveContactNetworkSIRLikelihoodWanted
