/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`lean/ComparatorChallenges/GaussianPropeller.lean` (`openai/math`, OpenAI):
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
The upstream source file supplies no separate copyright notice or author list.
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# First moments of Gaussian partitions

A Gaussian partition covers almost every point exactly once. Its energy sums the squares of
its parts' unnormalized first moments; parts of zero mass do not require any special convention.

The mathematical model follows `lean/ComparatorChallenges/GaussianPropeller.lean` in `openai/math`
(Apache License 2.0), at revision `3344da59991ed94f9ba711217b29c1d760badfa6`, lines 10–21.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace MetaMathlibExt

variable {d k l : ℕ}

/-- A Gaussian partition is a family of measurable parts with exactly one containing label at
almost every point for standard Gaussian measure. Individual parts may be empty. -/
def IsGaussianPartition (parts : Fin k → Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  (∀ i, MeasurableSet (parts i)) ∧
    ∀ᵐ x ∂(stdGaussian (EuclideanSpace ℝ (Fin d))), ∃! i : Fin k, x ∈ parts i

/-- The unnormalized first moment of a part, integrating the position vector against standard
Gaussian measure restricted to that part. -/
noncomputable def gaussianPartitionFirstMoment (part : Set (EuclideanSpace ℝ (Fin d))) :
    EuclideanSpace ℝ (Fin d) :=
  ∫ x in part, x ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))

/-- The energy of a family of Gaussian parts: the sum of the squared norms of their
unnormalized first moments, without dividing by the mass of any part. -/
noncomputable def gaussianPartitionEnergy (parts : Fin k → Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  ∑ i, ‖gaussianPartitionFirstMoment (parts i)‖ ^ 2

/-- An empty part has zero first moment. -/
@[simp] theorem gaussianPartitionFirstMoment_empty :
    gaussianPartitionFirstMoment (∅ : Set (EuclideanSpace ℝ (Fin d))) = 0 := by
  simp [gaussianPartitionFirstMoment]

/-- The Gaussian partition energy is nonnegative, even without the partition hypothesis. -/
theorem gaussianPartitionEnergy_nonneg (parts : Fin k → Set (EuclideanSpace ℝ (Fin d))) :
    0 ≤ gaussianPartitionEnergy parts := by
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The Gaussian partition energy vanishes exactly when every part has zero first moment. -/
theorem gaussianPartitionEnergy_eq_zero_iff (parts : Fin k → Set (EuclideanSpace ℝ (Fin d))) :
    gaussianPartitionEnergy parts = 0 ↔ ∀ i, gaussianPartitionFirstMoment (parts i) = 0 := by
  rw [gaussianPartitionEnergy, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp

/-- Relabeling the parts by an equivalence preserves the Gaussian partition energy. -/
theorem gaussianPartitionEnergy_reindex (e : Fin l ≃ Fin k)
    (parts : Fin k → Set (EuclideanSpace ℝ (Fin d))) :
    gaussianPartitionEnergy (parts ∘ e) = gaussianPartitionEnergy parts := by
  exact e.sum_comp fun i ↦ ‖gaussianPartitionFirstMoment (parts i)‖ ^ 2

end MetaMathlibExt
