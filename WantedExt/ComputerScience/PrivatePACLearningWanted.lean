/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.Privacy.Basic
public import CSLibExt.MachineLearning.PACLearning.Occam
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Private PAC learning and sample complexity

Binary private PAC learning as in S. P. Kasiviswanathan, H. K. Lee, K. Nissim,
S. Raskhodnikova and A. Smith, *What Can We Learn Privately?*, FOCS 2008,
SIAM J. Comput. 40 (2011), arXiv:0803.0924, Definitions 3.1 and 3.2;
A. Beimel, K. Nissim and U. Stemmer, *Characterizing the Sample Complexity
of Private Learners*, ITCS 2013, arXiv:1402.2224; and N. Alon, R. Livni,
M. Malliaris and S. Moran, *Private PAC Learning Implies Finite Littlestone
Dimension*, STOC 2019, arXiv:1806.00949, Section 3.

The explicit coins follow CSLib's `IsRPACLearnerFor`. Its fixed-learner
accuracy condition is expressed using the joint probability measure, so
privacy and accuracy constrain the same learner. On `realizableFamily H`,
`optimalError D H = 0`. Classifiers, their output laws, and accuracy events
are required to be measurable; neither the domain nor the class is assumed
finite. Properness is a separate, pointwise restriction on all coin outcomes.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace Cslib.MachineLearning.PACLearning

/-- A binary learner with an explicit probability space of internal coins.
The output space `X → Bool` carries its product measurable space. -/
structure RandomizedLearner (X : Type*) [MeasurableSpace X] (n : ℕ) where
  /-- The internal randomness space. -/
  Ω : Type
  /-- Measurable events of the internal coins. -/
  [measurableSpace : MeasurableSpace Ω]
  /-- The law of the internal coins, independent of the training sample. -/
  coins : Measure Ω
  /-- The coin law has total mass one. -/
  [probabilityCoins : IsProbabilityMeasure coins]
  /-- The deterministic learner after the coins have been fixed. -/
  learn : Ω → Learner X Bool n
  /-- Each released classifier has a measurable output law. -/
  measurable_output : ∀ S, Measurable (fun ω => learn ω S)
  /-- Each classifier has a measurable disagreement event. -/
  measurable_hypothesis : ∀ ω S, Measurable (learn ω S)

attribute [instance] RandomizedLearner.measurableSpace RandomizedLearner.probabilityCoins

/-- Differential privacy on labelled samples, with at most one changed row. -/
def RandomizedLearner.IsPrivate {X : Type*} [MeasurableSpace X] {n : ℕ}
    (A : RandomizedLearner X n) (ε : ℝ≥0) (δ : ℝ≥0∞) : Prop :=
  Crypto.Privacy.DifferentiallyPrivate Crypto.Privacy.hammingAdj
    (fun S => A.coins.map (fun ω => A.learn ω S)) (ε : ℝ) δ

/-- Fixed-learner randomized PAC accuracy over a distribution family.
The product law includes both iid samples and independent internal coins.
For realizable distributions the threshold is simply `α`. -/
def RandomizedLearner.IsAccurate {X : Type*} [MeasurableSpace X] {n : ℕ}
    (A : RandomizedLearner X n) (H : ConceptClass X Bool)
    (α β : Ioo (0 : ℝ≥0) 1) (𝒟 : Set (Measure (X × Bool))) : Prop :=
  ∀ (D : Measure (X × Bool)) [IsProbabilityMeasure D], D ∈ 𝒟 →
    MeasurableSet {p : A.Ω × LabeledSample X Bool n |
      error D (A.learn p.1 p.2) ≤ optimalError D H + (α.val : ℝ≥0∞)} ∧
    1 - (β.val : ℝ≥0∞) ≤ (A.coins.prod (Measure.pi (fun _ : Fin n => D)))
      {p | error D (A.learn p.1 p.2) ≤ optimalError D H + (α.val : ℝ≥0∞)}

/-- Properness requires membership in the concept class for every sample
and every coin outcome, including outcomes of probability zero. -/
def RandomizedLearner.IsProper {X : Type*} [MeasurableSpace X] {n : ℕ}
    (A : RandomizedLearner X n) (H : ConceptClass X Bool) : Prop :=
  ∀ ω S, A.learn ω S ∈ H

/-- CSLib's learner-model interface restricted to a single witness satisfying
both privacy and randomized PAC accuracy. Properness is not required. -/
def privatePACLearnerModel {X : Type*} [MeasurableSpace X]
    (ε : ℝ≥0) (δ : ℝ≥0∞) : LearnerModel X Bool :=
  fun n α β H 𝒟 => ∃ A : RandomizedLearner X n,
    A.IsPrivate ε δ ∧ A.IsAccurate H α β 𝒟

/-- Private sample complexity on the realizable distribution family, using
CSLib's generic `sampleComplexity`. It returns zero when no learner exists;
the minimum characterization below requires a feasible sample size. -/
noncomputable def privateSampleComplexity {X : Type*} [MeasurableSpace X]
    (H : ConceptClass X Bool) (ε : ℝ≥0) (δ : ℝ≥0∞)
    (α β : Ioo (0 : ℝ≥0) 1) : ℕ :=
  sampleComplexity (privatePACLearnerModel ε δ) H α β (realizableFamily H)

/-- Private learnability with one learner family and nonnegative privacy
schedules chosen before accuracy and confidence (Alon et al., Section 3).
Negligibility is required for every real exponent. The limits concern
`n → ∞`; the values at the empty sample size impose no asymptotic condition. -/
def IsPrivatelyLearnable {X : Type*} [MeasurableSpace X]
    (H : ConceptClass X Bool) : Prop :=
  ∃ (ε δ : ℕ → ℝ≥0) (A : (n : ℕ) → RandomizedLearner X n),
    Tendsto (fun n => (ε n : ℝ)) atTop (𝓝 0) ∧
    (∀ c : ℝ, Tendsto (fun n => (δ n : ℝ) * (n : ℝ) ^ c) atTop (𝓝 0)) ∧
    (∀ n, (A n).IsPrivate (ε n) (δ n : ℝ≥0∞)) ∧
    ∀ α β : Ioo (0 : ℝ≥0) 1, ∃ n₀ : ℕ, ∀ n ≥ n₀,
      (A n).IsAccurate H α β (realizableFamily H)

/-- **Least private sample size.** If a private PAC learner exists at some
sample size, `privateSampleComplexity` is attained and is no greater than
any feasible size. Privacy and accuracy use the same randomized learner;
the probability includes iid labelled samples and its internal coins.

Sources: Kasiviswanathan et al., *What Can We Learn Privately?*,
arXiv:0803.0924, Definitions 3.1 and 3.2; Beimel, Nissim and Stemmer,
*Characterizing the Sample Complexity of Private Learners*, arXiv:1402.2224.
The feasibility hypothesis excludes CSLib's empty-set convention. -/
public theorem_wanted privateSampleComplexity_isLeast {X : Type*} [MeasurableSpace X]
    (H : ConceptClass X Bool) (ε : ℝ≥0) (δ : ℝ≥0∞)
    (α β : Ioo (0 : ℝ≥0) 1)
    (h : ∃ n, privatePACLearnerModel ε δ n α β H (realizableFamily H)) :
    IsLeast {n : ℕ | privatePACLearnerModel ε δ n α β H (realizableFamily H)}
      (privateSampleComplexity H ε δ α β)

end Cslib.MachineLearning.PACLearning
