/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.GeneralizationBounds.FiniteClass
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

@[expose] public section

open MeasureTheory Filter

namespace CSLibExt.MachineLearning.UniversalLearning

/-- Binary misclassification loss. -/
def zeroOneLoss {X : Type*} (f : X → Bool) (z : X × Bool) : ℝ :=
  if f z.1 = z.2 then 0 else 1

/-- Prediction error, using the expected-risk definition with binary loss. -/
noncomputable def predictionError {X : Type*} [MeasurableSpace X]
    (P : ProbabilityMeasure (X × Bool)) (f : X → Bool) : ℝ :=
  GeneralizationBounds.risk zeroOneLoss (P : Measure (X × Bool)) f

/-- Realizability is zero infimum error, with the empty infimum equal to infinity. -/
def IsRealizable {X : Type*} [MeasurableSpace X] (H : Set (X → Bool))
    (P : ProbabilityMeasure (X × Bool)) : Prop :=
  (⨅ f : H, ENNReal.ofReal (predictionError P f.val)) = 0

/-- Measurability for the completion of every finite measure on the domain. -/
def UniversallyMeasurable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (f : A → B) : Prop :=
  ∀ μ : Measure A, IsFiniteMeasure μ → NullMeasurable f μ

/-- A sequence of deterministic binary prediction maps. -/
abbrev LearningRule (X : Type*) :=
  (n : ℕ) → ((Fin n → X × Bool) × X) → Bool

/-- A learner has a universally measurable joint sample-and-test prediction map at each size. -/
def IsLearner {X : Type*} [MeasurableSpace X] (A : LearningRule X) : Prop :=
  ∀ n, UniversallyMeasurable (A n)

/-- Expected prediction error under the finite product law of an i.i.d. training sample. -/
noncomputable def learningCurve {X : Type*} [MeasurableSpace X]
    (A : LearningRule X) (P : ProbabilityMeasure (X × Bool)) (n : ℕ) : ℝ :=
  GeneralizationBounds.risk
    (fun B s => predictionError P (fun x => B n (s, x)))
    (Measure.pi (fun _ : Fin n => (P : Measure (X × Bool)))) A

/-- A natural-indexed rate taking values in `[0,1]` and tending to zero. -/
abbrev Rate :=
  {R : ℕ → ℝ // (∀ n, R n ∈ Set.Icc 0 1) ∧ Tendsto R atTop (nhds 0)}

/-- Real rescaling uses `R(max 1 ⌈cn⌉₊)`, so rate index zero is never read. -/
noncomputable def scaledRate (R : Rate) (c : ℝ) (n : ℕ) : ℝ :=
  R.val (max 1 ⌈c * n⌉₊)

/-- The four universal-rate predicates, together with their defining equivalences. -/
structure UniversalRateDefinitions (X : Type*) [MeasurableSpace X]
    (H : Set (X → Bool)) where
  learnableAtRate : Rate → Prop
  notLearnableFasterThan : Rate → Prop
  optimalUniversalRate : Rate → Prop
  requiresArbitrarilySlowRates : Prop
  learnableAtRate_iff : ∀ R, learnableAtRate R ↔
    ∃ A : LearningRule X, IsLearner A ∧
      ∀ P : ProbabilityMeasure (X × Bool), IsRealizable H P →
        ∃ C : ℝ, 0 < C ∧ ∃ c : ℝ, 0 < c ∧
          ∀ n : ℕ, 0 < n → learningCurve A P n ≤ C * scaledRate R c n
  notLearnableFasterThan_iff : ∀ R, notLearnableFasterThan R ↔
    ∀ A : LearningRule X, IsLearner A →
      ∃ P : ProbabilityMeasure (X × Bool), IsRealizable H P ∧
        ∃ C : ℝ, 0 < C ∧ ∃ c : ℝ, 0 < c ∧
          ∃ᶠ n : ℕ in atTop, 0 < n ∧ C * scaledRate R c n ≤ learningCurve A P n
  optimalUniversalRate_iff : ∀ R, optimalUniversalRate R ↔
    learnableAtRate R ∧ notLearnableFasterThan R
  requiresArbitrarilySlowRates_iff : requiresArbitrarilySlowRates ↔
    ∀ R : Rate, notLearnableFasterThan R

/-- Realizable distributions, learning curves, and universal learning rates for a measurable
binary concept class on a Polish space. The Polish parameter space `Θ`, jointly Borel map `h`,
and equality `hclass` express exactly the source's measurability condition on `H`.
Realizability uses the infimum, without requiring a concept attaining zero error. Learners
are deterministic and universally measurable; their outputs may be outside `H`.
The learning curve integrates prediction error over the i.i.d. sample law. The upper-rate
learner precedes the distribution quantifier, while a lower-rate distribution may depend on
the learner. Both positive constants may depend on the distribution. The lower bound holds
for infinitely many sample sizes; optimality means both bounds, and arbitrarily slow rates
means the lower-bound property for every `[0,1]`-valued rate tending to zero.

Both rate bounds use only positive sample sizes (`n ≥ 1`). The auxiliary natural-indexed
learner and rate include an unused index zero. Real rescaling `R(cn)` explicitly means
`R(max 1 ⌈cn⌉₊)`, using the natural ceiling clamped below by one, so `R(0)` is never read.
No monotonicity is assumed for rates; this rounding convention is part of the formulation.
The extension of lower bounds to randomized learners is a source remark, outside these
deterministic definitions.

Source: O. Bousquet, S. Hanneke, S. Moran, R. van Handel, and A. Yehudayoff,
*A Theory of Universal Learning*, STOC (2021), arXiv:2011.04483,
Section 1.4, Definition 1.4, and Definition 3.3. -/
def_wanted universal_rate_definitions
    (X Θ : Type*) [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Θ] [PolishSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    (H : Set (X → Bool)) (h : Θ × X → Bool) (hmeas : Measurable h)
    (hclass : H = Set.range (fun θ => fun x => h (θ, x))) :
    UniversalRateDefinitions X H

end CSLibExt.MachineLearning.UniversalLearning
