/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Distributions.GaussianPartitionMoments

/-! # Tests for Gaussian partition moments -/

open MeasureTheory ProbabilityTheory MetaMathlibExt
open scoped BigOperators

private def wholeAndEmpty (d : ℕ) (i : Fin 2) : Set (EuclideanSpace ℝ (Fin d)) :=
  if i = 0 then Set.univ else ∅

-- A partition may have an empty part. In this example every point has label 0.
example (d : ℕ) : IsGaussianPartition (wholeAndEmpty d) := by
  refine ⟨fun i ↦ ?_, Filter.Eventually.of_forall fun x ↦ ⟨0, ?_, ?_⟩⟩
  · by_cases hi : i = 0 <;> simp [wholeAndEmpty, hi]
  · simp [wholeAndEmpty]
  · intro i hi
    by_contra h
    simp [wholeAndEmpty, h] at hi

-- Covering every point with measurable parts is not enough: the label must be unique.
example (d : ℕ) :
    ¬ IsGaussianPartition (fun _ : Fin 2 ↦ (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) := by
  intro h
  have hFalse : ∀ᵐ _ ∂(stdGaussian (EuclideanSpace ℝ (Fin d))), False :=
    h.2.mono fun _ ⟨_, _, unique⟩ ↦
      (by decide : (0 : Fin 2) ≠ 1) ((unique 0 (Set.mem_univ _)).trans
        (unique 1 (Set.mem_univ _)).symm)
  exact (Filter.Eventually.exists hFalse).elim fun _ impossible ↦ impossible

-- No labels cannot cover a probability space, even when the dimension is zero.
example :
    ¬ IsGaussianPartition (fun i : Fin 0 ↦ (Fin.elim0 i : Set (EuclideanSpace ℝ (Fin 0)))) := by
  intro h
  have hFalse : ∀ᵐ _ ∂(stdGaussian (EuclideanSpace ℝ (Fin 0))), False :=
    h.2.mono fun _ ⟨i, _⟩ ↦ Fin.elim0 i
  exact (Filter.Eventually.exists hFalse).elim fun _ impossible ↦ impossible

-- The energy formula uses the restricted Gaussian integral and no mass denominator.
example {d k : ℕ} (parts : Fin k → Set (EuclideanSpace ℝ (Fin d))) :
    gaussianPartitionEnergy parts =
      ∑ i, ‖∫ x in parts i, x ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))‖ ^ 2 := rfl

example (d : ℕ) :
    gaussianPartitionEnergy (fun _ : Fin 2 ↦ (∅ : Set (EuclideanSpace ℝ (Fin d)))) = 0 := by
  simp [gaussianPartitionEnergy]

-- The whole space has zero first moment by centering, not because the part is empty.
example (d : ℕ) :
    gaussianPartitionFirstMoment (Set.univ : Set (EuclideanSpace ℝ (Fin d))) = 0 := by
  simp [gaussianPartitionFirstMoment, ProbabilityTheory.integral_id_stdGaussian]
