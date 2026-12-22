/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Numerical.FiniteDependencyFading
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Filter Topology

private def movingError (k i : ℕ) : ℝ := if i = k then 1 else 0

private noncomputable def movingState : ℕ → ℕ → ℝ
  | 0 => 0
  | k + 1 => fun i ↦ (1 / 2) * movingState k (i + 1) + movingError k i

private theorem error_range (k i : ℕ) : 0 ≤ movingError k i ∧ movingError k i ≤ 1 := by
  by_cases h : i = k <;> simp [movingError, h]

private theorem state_range (k i : ℕ) : 0 ≤ movingState k i ∧ movingState k i ≤ 2 := by
  induction k generalizing i with
  | zero => norm_num [movingState]
  | succ k ih =>
    change 0 ≤ (1 / 2) * movingState k (i + 1) + movingError k i ∧
      (1 / 2) * movingState k (i + 1) + movingError k i ≤ 2
    constructor <;> linarith [(ih (i + 1)).1, (ih (i + 1)).2,
      (error_range k i).1, (error_range k i).2]

private theorem error_vanishes (i : ℕ) : Tendsto (fun k ↦ movingError k i) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  refine ⟨i + 1, fun k hk ↦ ?_⟩
  have h : i ≠ k := by omega
  simpa [movingError, h] using hε

example (i : ℕ) : Tendsto (fun k ↦ movingState k i) atTop (𝓝 0) := by
  apply tendsto_zero_of_finite_dependency (fun j ↦ {j + 1}) movingState movingError
    (ρ := 1 / 2) (B := 2) (by norm_num) (by norm_num) (by norm_num) _ _ error_vanishes
  · intro k j
    simpa only [abs_of_nonneg (state_range k j).1] using (state_range k j).2
  · intro k j u _ h
    change |(1 / 2 : ℝ) * movingState k (j + 1) + movingError k j| ≤ _
    have neighbor := h (j + 1) (Finset.mem_singleton_self _)
    calc
      _ ≤ |(1 / 2 : ℝ) * movingState k (j + 1)| + |movingError k j| := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        exact add_le_add (mul_le_mul_of_nonneg_left neighbor (by norm_num)) (le_refl _)

-- The same trajectory does not vanish uniformly over all coordinates.
example (k : ℕ) : 1 ≤ movingState (k + 1) k := by
  change 1 ≤ (1 / 2 : ℝ) * movingState k (k + 1) + movingError k k
  have spike : movingError k k = 1 := by simp [movingError]
  rw [spike]
  linarith [(state_range k (k + 1)).1]
