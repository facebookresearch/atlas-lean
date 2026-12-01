/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Numerical.StochasticRounding
import Mathlib.Tactic.NormNum

/-!
# Tests for proportional stochastic rounding

The two endpoint probabilities on the input $1/4$ are unequal. A separate exact-input
case checks the coincident-neighbor branch.
-/

namespace Cslib.Algorithms.Lean.Numerical.StochasticRounding

open MeasureTheory ProbabilityTheory

private def values : Set ℝ := {0, 1}

private noncomputable def quarterNeighbors : Neighbors values (1 / 4) where
  lower := 0
  upper := 1
  lower_spec := by
    refine ⟨⟨by simp [values], by norm_num⟩, ?_⟩
    intro y hy
    have h := hy.1
    simp only [values, Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with rfl | rfl
    · exact le_rfl
    · have hb : (1 : ℝ) ≤ 1 / 4 := hy.2
      norm_num at hb
  upper_spec := by
    refine ⟨⟨by simp [values], by norm_num⟩, ?_⟩
    intro y hy
    have h := hy.1
    simp only [values, Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with rfl | rfl
    · have hb : (1 : ℝ) / 4 ≤ 0 := hy.2
      norm_num at hb
    · exact le_rfl

private theorem quarterProbability : (quarterNeighbors.probabilityUp : ℝ) = 1 / 4 := by
  have h : quarterNeighbors.lower < quarterNeighbors.upper := by
    change (0 : ℝ) < 1
    norm_num
  rw [Neighbors.probabilityUp_eq _ h]
  change ((1 / 4 : ℝ) - 0) / (1 - 0) = 1 / 4
  norm_num

example : quarterNeighbors.law.real {1} = 1 / 4 := by
  rw [Neighbors.law_eq_bernoulli]
  change (bernoulliMeasure (1 : ℝ) 0 quarterNeighbors.probabilityUp).real {1} = _
  rw [bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton 1) (by simp)
    (by norm_num), quarterProbability]

example : quarterNeighbors.law.real {0} = 3 / 4 := by
  rw [Neighbors.law_eq_bernoulli]
  change (bernoulliMeasure (1 : ℝ) 0 quarterNeighbors.probabilityUp).real {0} = _
  rw [bernoulliMeasure_real_apply_of_notMem_of_mem _ (measurableSet_singleton 0) (by norm_num)
    (by simp), quarterProbability]
  norm_num

private noncomputable def zeroNeighbors : Neighbors values 0 where
  lower := 0
  upper := 0
  lower_spec := ⟨⟨by simp [values], le_rfl⟩, fun _ hy => hy.2⟩
  upper_spec := ⟨⟨by simp [values], le_rfl⟩, fun _ hy => hy.2⟩

example : zeroNeighbors.law = Measure.dirac 0 :=
  zeroNeighbors.law_eq_dirac_of_mem (by simp [values])

end Cslib.Algorithms.Lean.Numerical.StochasticRounding
