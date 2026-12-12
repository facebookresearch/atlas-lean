/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.MultiaccuratePredictors

/-!
# Tests for multiaccurate predictors

* For every probability law, every predictor is `α`-multiaccurate with respect to the empty
  collection of auditors, for every `α`.
* For every probability law, the characterization applies to a bounded predictor and a collection
  of bounded auditors with integrable residuals.
* For the point mass at `((), true)` on `Unit × Bool`, with the single auditor `1`: the predictor
  `1` is `0`-multiaccurate, and the predictor `0` is `1`-multiaccurate but not `0`-multiaccurate,
  since its expected residual is `1`.
-/

open MeasureTheory Set

namespace Cslib.MachineLearning

/-- Every predictor is `α`-multiaccurate with respect to the empty collection of auditors. -/
example {X : Type*} [MeasurableSpace X] (D : Measure (X × Bool)) [IsProbabilityMeasure D]
    (p : X → ℝ) (α : ℝ) : (multiaccuracyPredicate D).1 p ∅ α := by
  simp [multiaccuracyPredicate]

/-- The characterization applies to a bounded predictor and bounded auditors with integrable
residuals. -/
example {X : Type*} [MeasurableSpace X] (D : Measure (X × Bool)) [IsProbabilityMeasure D]
    (p : X → ℝ) (C : Set (X → ℝ)) (α : ℝ) (hp : ∀ x, p x ∈ Icc (0 : ℝ) 1)
    (hC : ∀ c ∈ C, ∀ x, c x ∈ Icc (-1 : ℝ) 1)
    (hInt : ∀ c ∈ C, Integrable (fun z : X × Bool ↦ c z.1 * ((z.2.toNat : ℝ) - p z.1)) D) :
    (multiaccuracyPredicate D).1 p C α ↔
      ∀ c ∈ C, |∫ z : X × Bool, c z.1 * ((z.2.toNat : ℝ) - p z.1) ∂D| ≤ α :=
  (multiaccuracyPredicate D).2 p C α hp hC hInt

-- The point mass at `((), true)` on `Unit × Bool`.
private noncomputable abbrev pointMass : Measure (Unit × Bool) := Measure.dirac ((), true)

/-- The predictor `1` is `0`-multiaccurate with respect to the auditor `1`. -/
example : (multiaccuracyPredicate pointMass).1 (fun _ ↦ 1) {fun _ ↦ 1} 0 := by
  simp [multiaccuracyPredicate]

/-- The predictor `0` is `1`-multiaccurate with respect to the auditor `1`. -/
example : (multiaccuracyPredicate pointMass).1 (fun _ ↦ 0) {fun _ ↦ 1} 1 := by
  simp [multiaccuracyPredicate]

/-- The predictor `0` is not `0`-multiaccurate with respect to the auditor `1`: its expected
residual is `1`. -/
example : ¬ (multiaccuracyPredicate pointMass).1 (fun _ ↦ 0) {fun _ ↦ 1} 0 := by
  simp [multiaccuracyPredicate]

end Cslib.MachineLearning
