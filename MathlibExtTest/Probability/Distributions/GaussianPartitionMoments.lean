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
example (d : ℕ) : IsStdGaussianPartition (wholeAndEmpty d) := by
  refine ⟨fun i ↦ ?_, Filter.Eventually.of_forall fun x ↦ ⟨0, ?_, ?_⟩⟩
  · by_cases hi : i = 0 <;> simp [wholeAndEmpty, hi]
  · simp [wholeAndEmpty]
  · intro i hi
    by_contra h
    simp [wholeAndEmpty, h] at hi

-- Covering every point with measurable parts is not enough: the label must be unique.
example (d : ℕ) :
    ¬ IsStdGaussianPartition (fun _ : Fin 2 ↦ (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) := by
  intro h
  have hFalse : ∀ᵐ _ ∂(stdGaussian (EuclideanSpace ℝ (Fin d))), False :=
    h.2.mono fun _ ⟨_, _, unique⟩ ↦
      (by decide : (0 : Fin 2) ≠ 1) ((unique 0 (Set.mem_univ _)).trans
        (unique 1 (Set.mem_univ _)).symm)
  exact (Filter.Eventually.exists hFalse).elim fun _ impossible ↦ impossible

-- No labels cannot cover a probability space, even when the dimension is zero.
example :
    ¬ IsStdGaussianPartition (fun i : Fin 0 ↦ (Fin.elim0 i : Set (EuclideanSpace ℝ (Fin 0)))) := by
  intro h
  have hFalse : ∀ᵐ _ ∂(stdGaussian (EuclideanSpace ℝ (Fin 0))), False :=
    h.2.mono fun _ ⟨i, _⟩ ↦ Fin.elim0 i
  exact (Filter.Eventually.exists hFalse).elim fun _ impossible ↦ impossible

private abbrev GaussianLine := EuclideanSpace ℝ (Fin 1)

private def openHalves (i : Fin 2) : Set GaussianLine :=
  if i = 0 then {x | x 0 < 0} else {x | 0 < x 0}

-- The origin has no label, but the coordinate is nonzero almost surely.
example : IsStdGaussianPartition openHalves ∧ ¬ ∀ x, ∃! i, x ∈ openHalves i := by
  have hφ : MeasurePreserving (fun x : GaussianLine ↦ x 0)
      (stdGaussian GaussianLine) (gaussianReal 0 1) := by
    simpa using (measurePreserving_eval_multivariateGaussian (μ := (0 : GaussianLine))
      (S := (1 : Matrix (Fin 1) (Fin 1) ℝ)) (i := 0) Matrix.PosSemidef.one)
  let _ : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hne : ∀ᵐ x ∂stdGaussian GaussianLine, x 0 ≠ 0 :=
    hφ.quasiMeasurePreserving.ae ((gaussianReal 0 1).ae_ne 0)
  have hm : Measurable (fun x : GaussianLine ↦ x 0) := by fun_prop
  refine ⟨⟨?_, hne.mono fun x hx ↦ ?_⟩, ?_⟩
  · intro i
    by_cases hi : i = 0
    · simpa [openHalves, hi] using measurableSet_lt hm (measurable_const (a := (0 : ℝ)))
    · simpa [openHalves, hi] using measurableSet_lt (measurable_const (a := (0 : ℝ))) hm
  · rcases lt_or_gt_of_ne hx with hneg | hpos
    · refine ⟨0, by simpa [openHalves] using hneg, ?_⟩
      intro i hi
      by_contra hi₀
      exact (not_lt_of_gt hneg) (by simpa [openHalves, hi₀] using hi)
    · refine ⟨1, by simpa [openHalves] using hpos, ?_⟩
      intro i hi
      refine Fin.eq_one_of_ne_zero i fun hi₀ ↦ (not_lt_of_gt hpos) ?_
      simpa [openHalves, hi₀] using hi
  · intro h
    obtain ⟨i, hi, _⟩ := h 0
    by_cases hi₀ : i = 0 <;> simp [openHalves, hi₀] at hi

-- The energy formula uses the restricted Gaussian integral and no mass denominator.
example {d k : ℕ} (parts : Fin k → Set (EuclideanSpace ℝ (Fin d))) :
    stdGaussianPartitionEnergy parts =
      ∑ i, ‖∫ x in parts i, x ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))‖ ^ 2 := rfl

example (d : ℕ) :
    stdGaussianPartitionEnergy (fun _ : Fin 2 ↦ (∅ : Set (EuclideanSpace ℝ (Fin d)))) = 0 := by
  simp [stdGaussianPartitionEnergy]

-- The whole space has zero first moment by centering, not because the part is empty.
example (d : ℕ) :
    stdGaussianFirstMoment (Set.univ : Set (EuclideanSpace ℝ (Fin d))) = 0 := by
  simp [stdGaussianFirstMoment, ProbabilityTheory.integral_id_stdGaussian]
