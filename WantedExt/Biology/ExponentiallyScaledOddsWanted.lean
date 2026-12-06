/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Diagnostics.BinaryObservation
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.Basic

@[expose] public section

namespace WantedExt.Biology.ExponentiallyScaledOddsWanted

open MeasureTheory ProbabilityTheory

/-- The six evidence categories used by the exponentially scaled model. -/
inductive EvidenceKind
  | supporting | moderate | strong | veryStrong | benignSupporting | benignStrong
  deriving DecidableEq

/-- Likelihood ratios at the four pathogenic levels and reciprocal benign levels. -/
noncomputable def evidenceOdds (O_Su O_M O_St O_VSt : ℝ) : EvidenceKind → ℝ
  | .supporting => O_Su
  | .moderate => O_M
  | .strong => O_St
  | .veryStrong => O_VSt
  | .benignSupporting => O_Su⁻¹
  | .benignStrong => O_St⁻¹

/-- Natural-number counts in the six evidence categories. -/
def evidenceCount (N_Su N_M N_St N_VSt N_BSu N_BSt : ℕ) : EvidenceKind → ℕ
  | .supporting => N_Su
  | .moderate => N_M
  | .strong => N_St
  | .veryStrong => N_VSt
  | .benignSupporting => N_BSu
  | .benignStrong => N_BSt

/-- The likelihood ratio of an evidence event conditional on the two variant statuses. -/
noncomputable def likelihoodRatio {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (P E : Set Ω) : ℝ :=
  (μ[|P]).real E / (μ[|Pᶜ]).real E

/-- The posterior-based variant classification categories. -/
inductive Classification
  | pathogenic | likelyPathogenic | likelyBenign | benign | uncertainSignificance
  deriving DecidableEq

/-- Posterior thresholds with the endpoint conventions of the Bayesian model. -/
noncomputable def classify (p : ℝ) : Classification := by
  classical
  exact if 99 / 100 < p then .pathogenic
    else if 9 / 10 < p then .likelyPathogenic
    else if p < 1 / 1000 then .benign
    else if p < 1 / 10 then .likelyBenign
    else .uncertainSignificance

/-- **Exponentially scaled odds of pathogenicity.** Evidence events are conditionally
independent given pathogenicity and given its complement. Their likelihood ratios multiply,
with pathogenic levels greater than one, common exponent `X > 1`, and reciprocal benign
levels. The six category counts give the combined exponent in the very-strong odds. Bayes'
rule gives the posterior and the five classification thresholds. At `X = 2` and very-strong
odds `350`, the exact levels are eighth, fourth and square roots of `350`, and `350` itself;
the displayed values `2.08`, `4.33`, `18.7` are rounded approximations.

The finite index type represents the finitely many evidence items in a classification.
Measurability and positive conditional evidence mass under the nonpathogenic status ensure
that the likelihood ratios and posterior have their probabilistic meaning. The PPV clause
uses `MathlibExt.Biology.Diagnostics.BinaryObservation.ppv_eq` with sensitivity equal to the
joint evidence probability given pathogenicity, and specificity equal to one minus the joint
evidence probability given nonpathogenicity.

Sources: S. V. Tavtigian et al., "Modeling the ACMG/AMP variant classification guidelines as a
Bayesian classification framework", Genetics in Medicine (2018), Methods Equations (1)–(2),
Results Equations (3)–(4), https://doi.org/10.1038/gim.2017.210;
S. Richards et al., "Standards and guidelines for the interpretation of sequence variants",
Genetics in Medicine (2015), https://doi.org/10.1038/gim.2015.30. -/
public theorem_wanted exponentially_scaled_odds
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (P : Set Ω) (E : ι → Set Ω)
    (kind : ι → EvidenceKind) (P₀ X O_Su O_M O_St O_VSt : ℝ)
    (N_Su N_M N_St N_VSt N_BSu N_BSt : ℕ)
    (hP : MeasurableSet P) (hE : ∀ i, MeasurableSet (E i))
    (hprior : μ.real P = P₀) (hprior_pos : 0 < P₀) (hprior_lt_one : P₀ < 1)
    (hX : 1 < X)
    (hpathogenic : 1 < O_Su ∧ 1 < O_M ∧ 1 < O_St ∧ 1 < O_VSt)
    (hscale : O_Su ^ X = O_M ∧ O_M ^ X = O_St ∧ O_St ^ X = O_VSt)
    (hindep_P : iIndepSet E μ[|P]) (hindep_B : iIndepSet E μ[|Pᶜ])
    (hpositive : ∀ i, 0 < (μ[|Pᶜ]).real (E i))
    (hratios : ∀ i, likelihoodRatio μ P (E i) = evidenceOdds O_Su O_M O_St O_VSt (kind i))
    (hcounts : ∀ k, (Finset.univ.filter (fun i => kind i = k)).card =
      evidenceCount N_Su N_M N_St N_VSt N_BSu N_BSt k) :
    let jointEvidence := ⋂ i, E i
    let O_P := likelihoodRatio μ P jointEvidence
    let Post_P := (μ[|jointEvidence]).real P
    (∀ i, kind i = .benignSupporting ∨ kind i = .benignStrong →
      0 < likelihoodRatio μ P (E i) ∧ likelihoodRatio μ P (E i) < 1) ∧
    O_P = ∏ i, evidenceOdds O_Su O_M O_St O_VSt (kind i) ∧
    O_P = O_VSt ^ ((N_Su : ℝ) / X ^ (3 : ℕ) + (N_M : ℝ) / X ^ (2 : ℕ) +
      (N_St : ℝ) / X + (N_VSt : ℝ) - (N_BSu : ℝ) / X ^ (3 : ℕ) - (N_BSt : ℝ) / X) ∧
    0 < O_P ∧ 0 < Post_P ∧ Post_P < 1 ∧
    Post_P = MathlibExt.Biology.Diagnostics.BinaryObservation.ppv
      (P₀, (μ[|P]).real jointEvidence, 1 - (μ[|Pᶜ]).real jointEvidence) ∧
    Post_P = O_P * P₀ / ((O_P - 1) * P₀ + 1) ∧
    (classify Post_P = .pathogenic ↔ 99 / 100 < Post_P) ∧
    (classify Post_P = .likelyPathogenic ↔ 9 / 10 < Post_P ∧ Post_P ≤ 99 / 100) ∧
    (classify Post_P = .likelyBenign ↔ 1 / 1000 ≤ Post_P ∧ Post_P < 1 / 10) ∧
    (classify Post_P = .benign ↔ Post_P < 1 / 1000) ∧
    (classify Post_P = .uncertainSignificance ↔ 1 / 10 ≤ Post_P ∧ Post_P ≤ 9 / 10) ∧
    (X = 2 → O_VSt = 350 →
      O_Su = (350 : ℝ) ^ (1 / 8 : ℝ) ∧
      O_M = (350 : ℝ) ^ (1 / 4 : ℝ) ∧
      O_St = (350 : ℝ) ^ (1 / 2 : ℝ) ∧
      |O_Su - 2.08| < 0.005 ∧ |O_M - 4.33| < 0.005 ∧ |O_St - 18.7| < 0.05)

end WantedExt.Biology.ExponentiallyScaledOddsWanted
