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

end CSLibExt.MachineLearning.UniversalLearning
