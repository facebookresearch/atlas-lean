/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.LinearAlgebra.Matrix.HadamardCubeFibers
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Cube-fiber cancellation checks -/

open scoped BigOperators Matrix

private def triple (u : ℂ) : Fin 3 → ℂ := ![1, u, u ^ 2]

-- The three entries are distinct roots of unity under these hypotheses, and the selected fiber
-- is the entire nonempty index set. The second moment uses the same three roots in another order.
example (u : ℂ) (hu : ‖u‖ = 1) (h : u ^ 2 + u + 1 = 0) :
    ∑ i ∈ Finset.univ.filter (fun i => triple u i ^ 3 = 1), triple u i = 0 := by
  have hcube : u ^ 3 = 1 := by
    calc
      _ = (u - 1) * (u ^ 2 + u + 1) + 1 := by ring
      _ = _ := by rw [h, mul_zero, zero_add]
  have hcube₂ : (u ^ 2) ^ 3 = 1 := by rw [← pow_mul, show 2 * 3 = 3 * 2 by decide,
    pow_mul, hcube, one_pow]
  have hunit (i : Fin 3) : ‖triple u i‖ = 1 := by
    fin_cases i <;> simp [triple, pow_two, hu]
  have hfirst : ∑ i, triple u i = 0 := by
    simp [triple, Fin.sum_univ_three]
    linear_combination h
  have hquad : (u ^ 2) ^ 2 = u := by
    calc
      _ = u ^ 3 * u := by ring
      _ = _ := by rw [hcube, one_mul]
  have hsecond : ∑ i, triple u i ^ 2 = 0 := by
    simp [triple, Fin.sum_univ_three, hquad]
    linear_combination h
  have hcubes (i : Fin 3) : triple u i ^ 3 = 1 ∨ triple u i ^ 3 = -1 := by
    left
    fin_cases i <;> simp [triple, hcube, hcube₂]
  exact Complex.sum_eq_zero_filter_cube_of_two_values (triple u) hunit hfirst hsecond
    1 (-1) (by norm_num) hcubes
