/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.RelaxedMetricLearning
import Mathlib.Tactic.NormNum

open scoped BigOperators
open Domains.Biology.ComputationalBiology.RelaxedMetricLearning

namespace Domains.Biology.ComputationalBiology.RelaxedMetricLearningTest

private noncomputable def sampleMatrix : MatrixSpace 2 :=
  WithLp.toLp 2 fun a => if a.1 = 0 ∧ a.2 = 0 then 2 else 0

private def sampleData : Fin 2 → Fin 2 → ℝ := ![![0, 0], ![1, 0]]

-- The Frobenius norm, rather than a matrix operator norm, is being used.
example : ‖sampleMatrix‖ ^ 2 = 4 := by
  rw [norm_sq_eq]
  norm_num [sampleMatrix, Fin.sum_univ_two]

-- A nonzero quadratic score on concrete vectors.
example : pairDistance sampleData sampleMatrix (0, 1) = 2 := by
  rw [pairDistance_eq]
  norm_num [sampleMatrix, sampleData, Fin.sum_univ_two]

-- Zero-dimensional matrices have the correct norm and quadratic score.
example (M : MatrixSpace 0) : ‖M‖ ^ 2 = 0 := by
  simp [norm_sq_eq]

example {n : ℕ} (x : Fin n → Fin 0 → ℝ) (M : MatrixSpace 0) (t : Fin n × Fin n) :
    pairDistance x M t = 0 := by
  simp [pairDistance_eq]

-- An empty training set really has a zero-matrix minimizer, for every penalty and threshold.
example {n p : ℕ} (x : Fin n → Fin p → ℝ) (C γ : ℝ) (ζ : (Fin n × Fin n) → ℝ) :
    IsOptimal x ∅ ∅ C (0 : MatrixSpace p) γ ζ := by
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro i j
      rfl
    all_goals simp
  · intro M' γ' ζ' _
    simp [objective]

-- Every optimizer for an empty training set is zero, not just the optimizer above.
example {n p : ℕ} (x : Fin n → Fin p → ℝ) (C : ℝ) (M : MatrixSpace p)
    (γ : ℝ) (ζ : (Fin n × Fin n) → ℝ) (h : IsOptimal x ∅ ∅ C M γ ζ) : M = 0 := by
  classical
  obtain ⟨α, hα⟩ := representer x ∅ ∅ C M γ ζ h
  have hsum : (∑ t : {t : Fin n × Fin n // t ∈ (∅ : Finset _) ∪ ∅},
      α t • pairMatrix x t.1) = 0 := by
    apply Finset.sum_eq_zero
    intro t _
    have : False := by simpa using t.property
    exact this.elim
  rw [hsum] at hα
  exact hα

-- Smoke-test the actual optimality interface with arbitrary data, penalty and slacks.
example {n p : ℕ} (x : Fin n → Fin p → ℝ) (I N : Finset (Fin n × Fin n)) (C : ℝ)
    (M : MatrixSpace p) (γ : ℝ) (ζ : (Fin n × Fin n) → ℝ)
    (h : IsOptimal x I N C M γ ζ) :
    ∃ α : {t // t ∈ I ∪ N} → ℝ, M = ∑ t, α t • pairMatrix x t.1 :=
  representer x I N C M γ ζ h

#print axioms Domains.Biology.ComputationalBiology.RelaxedMetricLearning.representer

end Domains.Biology.ComputationalBiology.RelaxedMetricLearningTest
