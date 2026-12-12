/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Omics.HierarchicalCount
public import Mathlib.Combinatorics.SimpleGraph.Basic

/-!
# Complete-data inference for SIR epidemics on adaptive contact networks

This file states the complete-data likelihood and inference results of Bu, Aiello, Xu and
Volfovsky for an SIR epidemic coupled to an adaptive contact network. A history starts from one
infectious index case and records each subsequent infection, recovery, link activation and link
termination after a positive waiting time. Every state is derived by applying those events to the
initial disease labels and graph.

The source is F. Bu, A. E. Aiello, J. Xu and A. Volfovsky, "Likelihood-based Inference for
Partially Observed Epidemics on Dynamic Networks", arXiv:1910.04221 (2020), Section 3.2,
https://doi.org/10.48550/arXiv.1910.04221.
-/

@[expose] public section

open ProbabilityTheory
open scoped BigOperators

namespace WantedExt.Biology.Epidemiology.AdaptiveContactNetworkSIRLikelihoodWanted

/-- The disease state of one person in the SIR model of Bu et al. -/
inductive DiseaseState where
  | susceptible
  | infectious
  | recovered
  deriving DecidableEq

/-- A susceptible or recovered person is healthy in the adaptive-network model. -/
def DiseaseState.Healthy : DiseaseState → Prop
  | .susceptible | .recovered => True
  | .infectious => False

instance (x : DiseaseState) : Decidable x.Healthy :=
  match x with
  | .susceptible => isTrue trivial
  | .infectious => isFalse id
  | .recovered => isTrue trivial

/-- A disease labeling and simple contact graph for a closed population of `N` people. -/
structure State (N : ℕ) where
  /-- The current SIR label of each person. -/
  disease : Fin N → DiseaseState
  /-- The current undirected contact network. -/
  network : SimpleGraph (Fin N)

/-- The three link types whose activation and termination rates depend on endpoint health. -/
inductive LinkKind where
  | healthyHealthy
  | healthyInfectious
  | infectiousInfectious
  deriving DecidableEq

/-- The eight rate parameters of the adaptive-network SIR process. -/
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

/-- The number of people whose current disease state is infectious. -/
noncomputable def State.infectiousCount {N : ℕ} (s : State N) : ℕ := by
  classical
  exact (Finset.univ.filter fun p => s.disease p = .infectious).card

/-- The number of people whose current disease state is susceptible or recovered. -/
noncomputable def State.healthyCount {N : ℕ} (s : State N) : ℕ := by
  classical
  exact (Finset.univ.filter fun p => (s.disease p).Healthy).card

/-- The number of infectious neighbors of person `p`. This is the multiplicity in the infection
hazard of Bu et al., Eq. (14). -/
noncomputable def State.infectiousNeighborCount {N : ℕ} (s : State N) (p : Fin N) : ℕ := by
  classical
  exact (Finset.univ.filter fun q => s.network.Adj p q ∧ s.disease q = .infectious).card

/-- The number of susceptible–infectious links in the current graph. Each undirected link is counted
once, with its susceptible endpoint first. -/
noncomputable def State.susceptibleInfectiousLinks {N : ℕ} (s : State N) : ℕ := by
  classical
  exact ((Finset.univ ×ˢ Finset.univ).filter fun pq : Fin N × Fin N =>
    s.disease pq.1 = .susceptible ∧ s.disease pq.2 = .infectious ∧
      s.network.Adj pq.1 pq.2).card

/-- The type of a possible link, determined by the disease states of its two endpoints. -/
def State.linkKind {N : ℕ} (s : State N) (p q : Fin N) : LinkKind :=
  if (s.disease p).Healthy then
    if (s.disease q).Healthy then .healthyHealthy else .healthyInfectious
  else if (s.disease q).Healthy then .healthyInfectious else .infectiousInfectious

/-- The number of links of a given type in the current graph. For equal endpoint types the ordered
pair count is divided by two; a healthy–infectious link has a unique healthy-first orientation. -/
noncomputable def State.linkCount {N : ℕ} (s : State N) : LinkKind → ℕ := by
  classical
  intro k
  exact match k with
  | .healthyHealthy =>
      ((Finset.univ ×ˢ Finset.univ).filter fun pq : Fin N × Fin N =>
        (s.disease pq.1).Healthy ∧ (s.disease pq.2).Healthy ∧
          s.network.Adj pq.1 pq.2).card / 2
  | .healthyInfectious =>
      ((Finset.univ ×ˢ Finset.univ).filter fun pq : Fin N × Fin N =>
        (s.disease pq.1).Healthy ∧ s.disease pq.2 = .infectious ∧
          s.network.Adj pq.1 pq.2).card
  | .infectiousInfectious =>
      ((Finset.univ ×ˢ Finset.univ).filter fun pq : Fin N × Fin N =>
        s.disease pq.1 = .infectious ∧ s.disease pq.2 = .infectious ∧
          s.network.Adj pq.1 pq.2).card / 2

/-- The type of a link-rate parameter. -/
def Parameter.activation : LinkKind → Parameter
  | .healthyHealthy => .activationHH
  | .healthyInfectious => .activationHI
  | .infectiousInfectious => .activationII

/-- The type of a link-termination parameter. -/
def Parameter.termination : LinkKind → Parameter
  | .healthyHealthy => .terminationHH
  | .healthyInfectious => .terminationHI
  | .infectiousInfectious => .terminationII

/-- The number of eligible people or links governed by parameter `q` in state `s`. These are the
terms `SI`, `I`, `M_max - M`, and `M` in Bu et al., Eq. (14). -/
noncomputable def State.eligible {N : ℕ} (s : State N) : Parameter → ℕ
  | .infection => s.susceptibleInfectiousLinks
  | .recovery => s.infectiousCount
  | .activationHH => (s.healthyCount).choose 2 - s.linkCount .healthyHealthy
  | .activationHI => s.healthyCount * s.infectiousCount - s.linkCount .healthyInfectious
  | .activationII => (s.infectiousCount).choose 2 - s.linkCount .infectiousInfectious
  | .terminationHH => s.linkCount .healthyHealthy
  | .terminationHI => s.linkCount .healthyInfectious
  | .terminationII => s.linkCount .infectiousInfectious

/-- An observed jump of the coupled epidemic and adaptive network. -/
inductive Event (N : ℕ) where
  | infection (person : Fin N)
  | recovery (person : Fin N)
  | activation (first second : Fin N)
  | termination (first second : Fin N)
  deriving DecidableEq

/-- The one-edge simple graph on `p` and `q`; it is empty when `p = q`. -/
def pairGraph {N : ℕ} (p q : Fin N) : SimpleGraph (Fin N) :=
  SimpleGraph.fromRel fun x y => x = p ∧ y = q

/-- Apply an observed jump to the disease labels or contact graph. -/
def Event.apply {N : ℕ} (e : Event N) (s : State N) : State N :=
  match e with
  | .infection p => {s with disease := Function.update s.disease p .infectious}
  | .recovery p => {s with disease := Function.update s.disease p .recovered}
  | .activation p q => {s with network := s.network ⊔ pairGraph p q}
  | .termination p q => {s with network := s.network \ pairGraph p q}

/-- An observed jump is valid when it changes the indicated disease state or link. An infection
also requires an infectious neighbor, as in the closed-population model of Bu et al. -/
noncomputable def Event.Valid {N : ℕ} (e : Event N) (s : State N) : Prop :=
  match e with
  | .infection p => s.disease p = .susceptible ∧ 0 < s.infectiousNeighborCount p
  | .recovery p => s.disease p = .infectious
  | .activation p q => p ≠ q ∧ ¬s.network.Adj p q
  | .termination p q => p ≠ q ∧ s.network.Adj p q

/-- The rate parameter governing an observed jump, classified in its pre-jump state. -/
def Event.parameter {N : ℕ} (e : Event N) (s : State N) : Parameter :=
  match e with
  | .infection _ => .infection
  | .recovery _ => .recovery
  | .activation p q => .activation (s.linkKind p q)
  | .termination p q => .termination (s.linkKind p q)

/-- The parameter-independent multiplicity in Bu et al.'s likelihood. It is the
infectious-neighbor count for an infection, one for a recovery, and the number of eligible links
for a network event, as in Eq. (14). Because a `TimedEvent` names the changed pair, the network
multiplicity makes the source's likelihood proportional, rather than equal, to the labeled
continuous-time Markov-chain path density. -/
noncomputable def Event.multiplicity {N : ℕ} (e : Event N) (s : State N) : ℕ :=
  match e with
  | .infection p => s.infectiousNeighborCount p
  | .recovery _ => 1
  | .activation p q => s.eligible (.activation (s.linkKind p q))
  | .termination p q => s.eligible (.termination (s.linkKind p q))

/-- The observed-event factor in Bu et al., Eq. (14): the governing rate parameter times the
source's parameter-independent event multiplicity. -/
noncomputable def Event.likelihoodFactor {N : ℕ} (θ : Parameter → ℝ) (e : Event N)
    (s : State N) : ℝ :=
  θ (e.parameter s) * e.multiplicity s

/-- An observed jump after a strictly positive waiting time. -/
structure TimedEvent (N : ℕ) where
  /-- Time elapsed since the preceding observed jump. -/
  wait : ℝ
  /-- Consecutive observed jumps occur at strictly increasing times. -/
  wait_pos : 0 < wait
  /-- The observed epidemic or network jump. -/
  event : Event N

/-- Every event in a history is valid in the state obtained by applying its predecessors. -/
def ValidSteps {N : ℕ} : State N → List (TimedEvent N) → Prop
  | _, [] => True
  | s, step :: rest => step.event.Valid s ∧ ValidSteps (step.event.apply s) rest

/-- A complete observation of the coupled process. The index case is infectious at time zero and
every other person is susceptible. `finalWait` is the event-free interval from the final jump to the
observation horizon. Thus infections counted in `steps` exclude the index case, matching
`n_E - 1` in Bu et al. -/
structure CompleteHistory (N : ℕ) where
  /-- Disease labels and contact graph at time zero. -/
  initial : State N
  /-- The person infectious at time zero. -/
  indexCase : Fin N
  /-- The index case is infectious in the initial state. -/
  index_infectious : initial.disease indexCase = .infectious
  /-- Every person other than the index case is initially susceptible. -/
  others_susceptible : ∀ p, p ≠ indexCase → initial.disease p = .susceptible
  /-- All subsequent observed jumps, in chronological order. -/
  steps : List (TimedEvent N)
  /-- Every jump is valid after applying all of its predecessors. -/
  valid : ValidSteps initial steps
  /-- Time from the final jump to the observation horizon. -/
  finalWait : ℝ
  /-- The final event-free interval has nonnegative length. -/
  finalWait_nonneg : 0 ≤ finalWait

/-- The number of events governed by `q`, derived from the valid history and its pre-jump states. -/
def eventCountFrom {N : ℕ} (s : State N) : List (TimedEvent N) → Parameter → ℕ
  | [], _ => 0
  | step :: rest, q =>
      (if step.event.parameter s = q then 1 else 0) +
        eventCountFrom (step.event.apply s) rest q

/-- The exposure for `q`, obtained by integrating its eligible count over every dwell interval. -/
noncomputable def exposureFrom {N : ℕ} (finalWait : ℝ) (s : State N) :
    List (TimedEvent N) → Parameter → ℝ
  | [], q => finalWait * s.eligible q
  | step :: rest, q =>
      step.wait * s.eligible q + exposureFrom finalWait (step.event.apply s) rest q

/-- The product of the parameter-independent multiplicities of all observed events. -/
noncomputable def eventFactorFrom {N : ℕ} (s : State N) : List (TimedEvent N) → ℝ
  | [] => 1
  | step :: rest => step.event.multiplicity s *
      eventFactorFrom (step.event.apply s) rest

/-- The total jump rate in state `s`. This is the integrand in the exponential term of Bu et al.,
Eq. (14). -/
noncomputable def totalRate {N : ℕ} (θ : Parameter → ℝ) (s : State N) : ℝ :=
  ∑ q, θ q * s.eligible q

/-- Bu et al.'s complete-data likelihood, Eq. (14): each observed jump contributes the
source's event factor, and each dwell contributes `exp (-totalRate * wait)`. For network jumps this
is proportional to the labeled continuous-time Markov-chain path density by the positive,
parameter-independent product of eligible-pair counts. -/
noncomputable def sourceLikelihoodFrom {N : ℕ} (θ : Parameter → ℝ) (finalWait : ℝ) :
    State N → List (TimedEvent N) → ℝ
  | s, [] => Real.exp (-(totalRate θ s * finalWait))
  | s, step :: rest =>
      step.event.likelihoodFactor θ s * Real.exp (-(totalRate θ s * step.wait)) *
        sourceLikelihoodFrom θ finalWait (step.event.apply s) rest

/-- The event count for one rate in a complete history. -/
def CompleteHistory.eventCount {N : ℕ} (H : CompleteHistory N) (q : Parameter) : ℕ :=
  eventCountFrom H.initial H.steps q

/-- The integrated eligible-unit exposure for one rate in a complete history. -/
noncomputable def CompleteHistory.exposure {N : ℕ} (H : CompleteHistory N)
    (q : Parameter) : ℝ :=
  exposureFrom H.finalWait H.initial H.steps q

/-- The count-over-exposure maximum-likelihood estimator for one rate. For a valid history,
zero exposure forces zero count, and Lean's `0 / 0 = 0` gives the boundary estimator. -/
noncomputable def CompleteHistory.mle {N : ℕ} (H : CompleteHistory N) (q : Parameter) : ℝ :=
  H.eventCount q / H.exposure q

/-- The parameter-independent product of event multiplicities in a complete history. -/
noncomputable def CompleteHistory.eventFactor {N : ℕ} (H : CompleteHistory N) : ℝ :=
  eventFactorFrom H.initial H.steps

/-- Bu et al.'s complete-data likelihood under the eight rate parameters. It is proportional to
the labeled continuous-time Markov-chain path density as `sourceLikelihoodFrom` describes. -/
noncomputable def CompleteHistory.sourceLikelihood {N : ℕ} (H : CompleteHistory N)
    (θ : Parameter → ℝ) : ℝ :=
  sourceLikelihoodFrom θ H.finalWait H.initial H.steps

/-- The joint density of independent Gamma priors for the eight rate parameters. -/
noncomputable def priorDensity (a b θ : Parameter → ℝ) : ℝ :=
  ∏ q, gammaPDFReal (a q) (b q) (θ q)

/-- **Complete-data likelihood and inference for an SIR epidemic on an adaptive contact network.**
For a valid complete history in a closed population starting from one infectious index case:

* Bu et al.'s likelihood factors into the observed-event multiplicities and eight terms
  `θ^count * exp (-θ * exposure)`;
* count divided by exposure jointly maximizes that likelihood over all nonnegative rate vectors;
  zero exposure forces zero count, whose estimator is `0 / 0 = 0`; and
* with independent Gamma priors of positive shape `a` and rate `b`, normalizing prior density times
  the likelihood gives independent Gamma posteriors with shape `a + count` and rate `b + exposure`.

Equation (14) and Theorems 3.1 and 3.2 of Bu et al. supply these results with the following explicit
conventions. Exposure integrates through `finalWait` to the observation horizon, as Eq. (14)'s
integral over `[0, T_max]` does; the displayed sums in Theorem 3.1 are the `finalWait = 0` case. The
posterior rate `b + exposure` extends the source's `b + count / mle` notation to zero counts. The
source shares one prior pair across the three activation rates and another across the three
termination rates; the vectors `a` and `b` allow separate positive pairs and contain that case. The
infection count excludes the index case because it is part of the initial condition. -/
theorem_wanted completeDataInference {N : ℕ} (H : CompleteHistory N)
    (a b : Parameter → ℝ) (ha : ∀ q, 0 < a q) (hb : ∀ q, 0 < b q) :
    (∀ θ : Parameter → ℝ,
      H.sourceLikelihood θ = H.eventFactor *
        ∏ q, θ q ^ H.eventCount q * Real.exp (-(θ q * H.exposure q))) ∧
      (∀ q, 0 ≤ H.mle q) ∧
      (∀ θ : Parameter → ℝ, (∀ q, 0 ≤ θ q) → H.sourceLikelihood θ ≤ H.sourceLikelihood H.mle) ∧
      ∃ z : ℝ, 0 < z ∧ ∀ θ : Parameter → ℝ,
        H.sourceLikelihood θ * priorDensity a b θ / z =
          ∏ q, gammaPDFReal (a q + H.eventCount q) (b q + H.exposure q) (θ q)

end WantedExt.Biology.Epidemiology.AdaptiveContactNetworkSIRLikelihoodWanted
