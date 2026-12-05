/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.DirichletProcessConjugacy

open MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

variable {X : Type*} [MeasurableSpace X] (α : ℝ) (hα : 0 < α) (H : Measure X)
  [IsProbabilityMeasure H]

-- No observations: the left side is the prior probability of an evaluation event.
example {D : Set X} (hD : MeasurableSet D) (q : ℝ≥0∞) :
    dirichletProcess α hα H {ν | ν D ≤ q} =
      ∫⁻ xs : Fin 0 → X,
        (haveI := isProbabilityMeasure_polyaUrnPredictive hα (H := H) xs;
          dirichletProcess (α + (0 : ℕ)) (add_pos_of_pos_of_nonneg hα (Nat.cast_nonneg 0))
            (polyaUrnPredictive α H xs)) {ν | ν D ≤ q} ∂blackwellMacQueen α H 0 := by
  have hS := measurableSet_le (Measure.measurable_coe hD) (measurable_const (a := q))
  have hpi : Set.univ.pi (Fin.elim0 : Fin 0 → Set X) = Set.univ := by
    ext xs
    simp only [Set.mem_univ_pi, Set.mem_univ, iff_true]
    intro i
    exact i.elim0
  simpa only [hpi, Measure.restrict_univ, Finset.univ_eq_empty, Finset.prod_empty,
    setLIntegral_one] using
    setLIntegral_dirichletProcess_prod α hα H (n := 0) Fin.elim0 (fun i ↦ i.elim0) hS

-- A restricted one-observation update for a measurable evaluation event, on any measurable X.
example {A D : Set X} (hA : MeasurableSet A) (hD : MeasurableSet D) (q : ℝ≥0∞) :
    ∫⁻ ν in {ν : Measure X | ν D ≤ q}, ν A ∂dirichletProcess α hα H =
      ∫⁻ xs in {xs : Fin 1 → X | xs 0 ∈ A},
        (haveI := isProbabilityMeasure_polyaUrnPredictive hα (H := H) xs;
          dirichletProcess (α + (1 : ℕ)) (add_pos_of_pos_of_nonneg hα (Nat.cast_nonneg 1))
            (polyaUrnPredictive α H xs)) {ν | ν D ≤ q} ∂blackwellMacQueen α H 1 := by
  have hS := measurableSet_le (Measure.measurable_coe hD) (measurable_const (a := q))
  have hpi : Set.univ.pi (fun _ : Fin 1 ↦ A) = {xs : Fin 1 → X | xs 0 ∈ A} := by
    ext xs
    simp only [Set.mem_univ_pi, Set.mem_ofPred_eq, Fin.forall_fin_one]
  simpa only [Fin.prod_univ_one, hpi] using
    setLIntegral_dirichletProcess_prod α hα H (fun _ : Fin 1 ↦ A) (fun _ ↦ hA) hS

end ProbabilityTheory
