/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Statistics.ConfidenceSet
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.Filter.Extr

@[expose] public section

namespace MathlibExt.Economics.StepdownConfidenceRegionWanted

open MeasureTheory MathlibExt.Probability.Statistics

/-- The extended-real supremum of the scaled statistics over a candidate set;
its value is `⊥` for the empty set and `⊤` for an unbounded-above family. -/
noncomputable def statisticSupremum {Θ Ω : Type*} (a : ℝ) (Qhat : Θ → Ω → ℝ)
    (K : Set Θ) (x : Ω) : EReal :=
  ⨆ θ ∈ K, ((a * Qhat θ x : ℝ) : EReal)

/-- Stage zero represents `S₁`. A stopping stage is frozen; otherwise the update
ranges over the whole parameter space. -/
noncomputable def candidateStages {Θ Ω : Type*} (a : ℝ) (Qhat : Θ → Ω → ℝ)
    (c : Set Θ → ℝ → Ω → ℝ) (α : ℝ) (x : Ω) : ℕ → Set Θ
  | 0 => Set.univ
  | j + 1 =>
    let K := candidateStages a Qhat c α x j
    if statisticSupremum a Qhat K x ≤ (c K (1 - α) x : EReal) then K
    else {θ | a * Qhat θ x ≤ c K (1 - α) x}

/-- Acceptance at the first stopping stage. If no stage stops, no parameter is
accepted, so this total extension of the algorithm returns the empty set. -/
def acceptedParameters {Θ Ω : Type*} (a : ℝ) (Qhat : Θ → Ω → ℝ)
    (c : Set Θ → ℝ → Ω → ℝ) (α : ℝ) (x : Ω) : Set Θ :=
  {θ | ∃ j : ℕ,
    (∀ k < j, ¬ statisticSupremum a Qhat (candidateStages a Qhat c α x k) x ≤
      (c (candidateStages a Qhat c α x k) (1 - α) x : EReal)) ∧
    statisticSupremum a Qhat (candidateStages a Qhat c α x j) x ≤
      (c (candidateStages a Qhat c α x j) (1 - α) x : EReal) ∧
    θ ∈ candidateStages a Qhat c α x j}

/-- The real measure of the joint rejection event for a set-indexed family. -/
noncomputable def familywiseErrorProbability {Θ Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Θ₀ : Set Θ) (R : Θ → Set Ω) : ℝ :=
  P.real {x | ∃ θ ∈ Θ₀, x ∈ R θ}

/-- The outputs and named predicates of the identified-set testing procedure. -/
structure TestingOutput (Θ Ω : Type*) where
  nullHypothesis : Θ → Prop
  criticalValuesAreMonotone : Prop
  confidenceRegion : Ω → Set Θ
  rejectionSet : Θ → Set Ω
  familywiseErrorRate : ℝ

/-- **Familywise error rate and the step-down confidence region for an identified set.**
For the law `P` of `n` observations and identified set `Θ₀ P`, the null indexed by
`θ` is `θ ∈ Θ₀ P`. When the optional population objective is present, `hQ` identifies
`Θ₀ P` with its minimizers over the whole parameter space.

The statistics are `a * Qhat θ x`; the critical values `c K (1 - α) x` retain their
dependence on both the data and the candidate set. Monotonicity means comparison
with `Θ₀ P` for every superset, at every observation; it is defined, not assumed.
Starting with `S₁ = Θ`, the procedure stops and accepts the current set when its
statistic supremum is at most its critical value. Otherwise the next set contains
exactly all parameters whose statistics are at most that critical value.
The confidence region is the accepted set, its rejection events are its membership
complements, and its familywise error rate is the probability of rejecting some
parameter in `Θ₀ P`. Test inversion uses `confSetOfTests`.

Suprema are taken in `EReal`, with empty supremum `-∞` and unbounded supremum `+∞`;
critical values remain finite real numbers. Natural-number stage zero denotes
`S₁`, and the sequence is frozen after stopping. No finiteness of the parameter
space or finite termination is assumed. On data for which no stage stops, the
region is explicitly extended to the empty set. The additional hypothesis
`hErrorMeas` requires the entire familywise-error event to be measurable; no
measurability inference from individual tests is made. The level satisfies
`0 < α < 1`. These conventions make the displayed definitions precise; the
empty-set extension does not assert termination or an error-control bound.

Source: J. P. Romano and A. M. Shaikh, "Inference for the identified set in partially
identified econometric models", Econometrica 78(1):169–211 (2010),
https://doi.org/10.3982/ECTA6706: Section 1, equation (1); Section 2.1.1,
equations (7)–(8); Section 2.1.2; Section 2.1.3, equation (12) and Algorithm 2.1. -/
def_wanted stepdownConfidenceRegion
    {Θ X : Type*} [MeasurableSpace X] (n : ℕ)
    (P : Measure (Fin n → X)) [IsProbabilityMeasure P]
    (Θ₀ : Measure (Fin n → X) → Set Θ)
    (Q : Option (Θ → Measure (Fin n → X) → ℝ))
    (hQ : ∀ q, Q = some q →
      Θ₀ P = {θ | IsMinOn (fun t => q t P) Set.univ θ})
    (a : ℝ) (Qhat : Θ → (Fin n → X) → ℝ)
    (c : Set Θ → ℝ → (Fin n → X) → ℝ)
    (α : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hErrorMeas : MeasurableSet
      {x | ∃ θ ∈ Θ₀ P, θ ∉ acceptedParameters a Qhat c α x}) :
    {d : TestingOutput Θ (Fin n → X) //
      (∀ θ, d.nullHypothesis θ ↔ θ ∈ Θ₀ P) ∧
      (d.criticalValuesAreMonotone ↔ ∀ x K, Θ₀ P ⊆ K →
        c (Θ₀ P) (1 - α) x ≤ c K (1 - α) x) ∧
      (∀ x, d.confidenceRegion x = acceptedParameters a Qhat c α x) ∧
      (∀ θ, d.rejectionSet θ = {x | θ ∉ d.confidenceRegion x}) ∧
      (∀ x, d.confidenceRegion x = confSetOfTests d.rejectionSet x) ∧
      d.familywiseErrorRate = familywiseErrorProbability P (Θ₀ P) d.rejectionSet}

end MathlibExt.Economics.StepdownConfidenceRegionWanted
