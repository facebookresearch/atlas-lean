/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ConditionalKernelInformation

/-! # Tests for the actual and fresh Gaussian regression experiments -/

open InformationTheory MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace MathlibExt.Probability

open SubsphereRegression

example {d k : ℕ} (p : (Signal d × Fin 2) × Rows k d) :
    exposedJointMap p =
      ((p.2, fun i ↦ ⟪p.2 i, (p.1.1 : EuclideanSpace ℝ (Fin d))⟫), p.1) := rfl

-- Exposing supplied rows takes the pushforward of the actual joint law, not a product law.
local instance : CompactSpace (Signal 2) := Metric.sphere.compactSpace 0 1

example (J : Measure ((Signal 2 × Fin 2) × Rows 1 2)) [IsFiniteMeasure J] :
    exposedInformation J = conditionalMutualInformation (J.map exposedJointMap) := rfl

-- Fresh rows instead come from a Gaussian product with the entire signal–state law.
example (P : Measure (Signal 2 × Fin 2)) [IsFiniteMeasure P] :
    freshInformation P 1 =
      exposedInformation (P.prod (FixedStream.rowsLaw (EuclideanSpace ℝ (Fin 2)) 1)) := rfl

example (P : Measure (Signal 2 × Fin 2)) [IsFiniteMeasure P] :
    averagedFreshInformation P = (freshInformation P 1).toReal := by
  have h : Finset.Icc (hybridFirst 2) (hybridLast 2) = {1} := by decide
  simp [averagedFreshInformation, h, show hybridCount 2 = 1 by decide]

example : hybridFirst 1 = 1 ∧ hybridLast 1 = 0 ∧ hybridCount 1 = 1 := by decide

example (P : Measure (Signal 1 × Fin 2)) [IsFiniteMeasure P] :
    averagedFreshInformation P = 0 := by
  have h : Finset.Icc (hybridFirst 1) (hybridLast 1) = ∅ := by decide
  simp only [averagedFreshInformation, h, Finset.sum_empty, zero_div]

end MathlibExt.Probability
