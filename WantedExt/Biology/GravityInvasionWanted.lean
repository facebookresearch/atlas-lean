/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.Extr
public import MathlibExt.Probability.Statistics.Survival.CoxPartialLikelihood

/-! # Partial likelihood of onset order under a gravity-type invasion hazard -/

@[expose] public section

namespace WantedExt.Biology.GravityInvasionWanted

open Finset
open MathlibExt.Probability.Statistics.CoxPartialLikelihood

/-- Population, connectivity and normalization exponents, and external seeding rate. -/
structure Parameters where
  mu : ℝ
  gamma : ℝ
  epsilon : ℝ
  rho : ℝ

/-- Distance weights use the negative connectivity exponent; mobility weights use it directly. -/
def connectivityExponent (distance : Bool) (gamma : ℝ) : ℝ :=
  if distance then -gamma else gamma

/-- The baseline-free invasion weight of candidate `k`, using the history at event `j`.
The numerator uses incoming connections and the normalization uses outgoing connections.
Real division and real powers are totalized outside their usual domains. -/
noncomputable def invasionWeight {n : ℕ} (t population : Fin n → ℝ)
    (d : Fin n → Fin n → ℝ) (distance : Bool) (θ : Parameters) (j k : Fin n) : ℝ :=
  population k ^ θ.mu *
    (∑ i with t i < t j, d i k ^ connectivityExponent distance θ.gamma) /
      (∑ l with l ≠ k, d k l ^ connectivityExponent distance θ.gamma) ^ θ.epsilon + θ.rho

/-- Every candidate intensity at event `j` uses the common baseline `baseline (t j)`
and the same already-infected locations, regardless of the candidate's onset time. -/
noncomputable def intensity {n : ℕ} (t population : Fin n → ℝ)
    (d : Fin n → Fin n → ℝ) (distance : Bool) (θ : Parameters)
    (baseline : ℝ → ℝ) (j k : Fin n) : ℝ :=
  baseline (t j) * invasionWeight t population d distance θ j k

/-- Conditional choice weight of candidate `k` in the risk set at event `j`.
It is a probability when the normalizations and total risk-set intensity are positive. -/
noncomputable def onsetProbability {n : ℕ} (t population : Fin n → ℝ)
    (d : Fin n → Fin n → ℝ) (distance : Bool) (θ : Parameters)
    (baseline : ℝ → ℝ) (j k : Fin n) : ℝ :=
  intensity t population d distance θ baseline j k /
    ∑ l ∈ riskSet t j, intensity t population d distance θ baseline j l

/-- The partial log-likelihood is the sum of the log probabilities of the observed onsets.
The finite log-likelihood interpretation requires positive observed probabilities. -/
noncomputable def logPartialLikelihood {n : ℕ} (t population : Fin n → ℝ)
    (d : Fin n → Fin n → ℝ) (distance : Bool) (baseline : ℝ → ℝ)
    (θ : Parameters) : ℝ :=
  ∑ j, Real.log (onsetProbability t population d distance θ baseline j j)

/-- The same sum of logs with the common baseline removed. -/
noncomputable def baselineFreeLogLikelihood {n : ℕ} (t population : Fin n → ℝ)
    (d : Fin n → Fin n → ℝ) (distance : Bool) (θ : Parameters) : ℝ :=
  ∑ j, Real.log (invasionWeight t population d distance θ j j /
    ∑ k ∈ riskSet t j, invasionWeight t population d distance θ j k)

/-- Source parameter constraints on the domain of a finite partial log-likelihood.
Positive normalizations exclude undefined divisions; positive observed invasion weights
exclude the undefined logarithm of a zero observed probability. -/
noncomputable def parameterDomain {n : ℕ} (t population : Fin n → ℝ)
    (d : Fin n → Fin n → ℝ) (distance : Bool) : Set Parameters :=
  {θ | θ.epsilon ∈ Set.Icc 0 1 ∧ 0 ≤ θ.rho ∧
    (∀ k, 0 < (∑ l with l ≠ k,
      d k l ^ connectivityExponent distance θ.gamma) ^ θ.epsilon) ∧
    ∀ j, 0 < invasionWeight t population d distance θ j j}

/-- Partial-likelihood estimates are feasible maximizers, when such maximizers exist. -/
noncomputable def IsEstimate {n : ℕ} (t population : Fin n → ℝ)
    (d : Fin n → Fin n → ℝ) (distance : Bool) (baseline : ℝ → ℝ)
    (θ : Parameters) : Prop :=
  θ ∈ parameterDomain t population d distance ∧
    IsMaxOn (logPartialLikelihood t population d distance baseline)
      (parameterDomain t population d distance) θ

/-- Under the gravity-type invasion hazard, the conditional onset probability is the
candidate's intensity divided by the total intensity of locations still at risk. All
intensities use the event time and the locations infected strictly before that time.
The arbitrary positive common baseline cancels from these probabilities, from their
sum-of-logs partial likelihood, and from its maximization criterion for the four parameters.
For distance connections the exponent is `-gamma`, and positive `gamma` makes the
connection kernel decrease with distance; mobility connections use `gamma`.

Probability normalization is asserted only with positive gravity normalizations and
positive total risk-set hazard. The finite log-likelihood is maximized on `parameterDomain`,
which additionally requires positive probabilities for the observed onsets. These are the
domain conditions needed by the source's divisions and logarithms, not an assumption that
a maximizer exists. In particular, `rho = 0` with an empty initial infected set gives zero
hazard at the first event, so that parameter choice has no finite log-likelihood here.
The displayed real formulas remain totalized outside these domains, including singleton
populations with a zero normalization and zero-hazard events.

Source: V. Charu, S. Zeger, J. Gog, O. N. Bjørnstad, S. Kissler, L. Simonsen,
B. T. Grenfell and C. Viboud, "Human mobility and the spatial transmission of influenza
in the United States", PLoS Computational Biology 13 (2017), e1005382, Materials and Methods,
"Semi-parametric mechanistic model of the infectious process",
https://doi.org/10.1371/journal.pcbi.1005382. -/
public theorem_wanted partialLikelihood_baseline_free
    (n : ℕ) (t population : Fin n → ℝ) (d : Fin n → Fin n → ℝ)
    (distance : Bool) (θ : Parameters) (baseline : ℝ → ℝ)
    (ht : Function.Injective t) (hpopulation : ∀ k, 0 < population k)
    (hd : ∀ i k, i ≠ k → 0 < d i k)
    (hbaseline : ∀ s, 0 < baseline s)
    (hepsilon : θ.epsilon ∈ Set.Icc 0 1) (hrho : 0 ≤ θ.rho) :
    (∀ j k : Fin n, k ∈ riskSet t j →
      onsetProbability t population d distance θ baseline j k =
        invasionWeight t population d distance θ j k /
          ∑ l ∈ riskSet t j, invasionWeight t population d distance θ j l) ∧
    (∀ j : Fin n,
      (∀ k, 0 < (∑ l with l ≠ k,
        d k l ^ connectivityExponent distance θ.gamma) ^ θ.epsilon) →
      0 < (∑ k ∈ riskSet t j, intensity t population d distance θ baseline j k) →
      (∀ k ∈ riskSet t j,
        onsetProbability t population d distance θ baseline j k ∈ Set.Icc 0 1) ∧
      (∑ k ∈ riskSet t j, onsetProbability t population d distance θ baseline j k) = 1) ∧
    logPartialLikelihood t population d distance baseline θ =
      baselineFreeLogLikelihood t population d distance θ ∧
    (∀ estimate : Parameters,
      IsEstimate t population d distance baseline estimate ↔
        estimate ∈ parameterDomain t population d distance ∧
          IsMaxOn (baselineFreeLogLikelihood t population d distance)
            (parameterDomain t population d distance) estimate) ∧
    connectivityExponent false θ.gamma = θ.gamma ∧
    connectivityExponent true θ.gamma = -θ.gamma ∧
    (0 < θ.gamma →
      AntitoneOn (fun x : ℝ => x ^ connectivityExponent true θ.gamma) (Set.Ioi 0))

end WantedExt.Biology.GravityInvasionWanted
