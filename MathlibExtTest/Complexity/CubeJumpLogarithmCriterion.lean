/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CubeJumpLogarithmCriterion
import Mathlib.Tactic

open BooleanCube Finset
open scoped BigOperators

open Real

example {n : ℕ} (m : Finset (Fin n) → ℝ) (pm : ∀ S, 0 < m S) (one : m ∅ = 1)
    (h : ∀ t : ℝ, 0 ≤ t → ∀ x : BoolCube n,
      0 ≤ (∑ S, exp (t * log (m S)) * cubeChi n S x) / (2 : ℝ) ^ n)
    (i j : Fin n) (ij : i ≠ j) : m {i} * m {j} ≤ m {i, j} := by
  obtain ⟨_, test, reps, _⟩ := cube_jump_logarithm_criterion n m pm one
  obtain ⟨w, _, nw, rep⟩ := reps.mpr (test.mp h)
  rw [rep {i}, rep {j}, rep {i, j}, ← exp_add, exp_le_exp, ← sum_add_distrib]
  apply sum_le_sum; intro x _
  have a := nw x
  cases hx : x i <;> cases hy : x j <;> simp [cubeChi, ij, cubeVal, hx, hy]; linarith
