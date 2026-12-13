/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Polynomial.QuadraticSimplexFejer
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace QuadraticSimplexFejerTest
open Finset SimplexInterpolation

private def K {d : ℕ} (x : Fin (d + 1) → ℝ) :=
  (∑ i, (x i * (2 * x i - 1)) ^ 2) + ∑ j, ∑ i ∈ univ.filter (· < j), (4 * x i * x j) ^ 2

-- Random interior point of a tetrahedron: normalize the integer sample (8,9,4,9), seed 134.
example : K ![4 / 15, 3 / 10, 2 / 15, 3 / 10] = 7757 / 16875 ∧
    K ![4 / 15, 3 / 10, 2 / 15, 3 / 10] < 1 := by
  norm_num [K, sum_filter, Fin.sum_univ_succ, Fin.reduceFinMk]

-- The triangle barycentre has deficit 30/81, but an edge midpoint has deficit zero.
example : 1 - K ![1 / 3, 1 / 3, 1 / 3] = 30 / 81 := by
  norm_num [K, sum_filter, Fin.sum_univ_succ, Fin.reduceFinMk]

example : K ![1 / 2, 0, 1 / 2] = 1 := by
  let x : Fin 3 → ℝ := ![1 / 2, 0, 1 / 2]
  have hn (i) : 0 ≤ x i := by fin_cases i <;> norm_num [x]
  apply (quadratic_simplex_fejer 2 x hn (by norm_num [x, Fin.sum_univ_succ])).2.mpr
  right; refine ⟨0, 2, by decide, ?_⟩; intro k; fin_cases k <;> norm_num [x]

-- A zero-dimensional simplex has one vertex and no unordered pairs.
example (x : Fin 1 → ℝ) (hx : x 0 = 1) : K x = 1 := by
  have e (i : Fin 1) : x i = 1 := by simpa only [Subsingleton.elim i 0] using hx
  apply (quadratic_simplex_fejer 0 x (fun i ↦ (e i).symm ▸ zero_le_one) (by simp [e])).2.mpr
  left; refine ⟨0, fun k ↦ ?_⟩
  have hk : k = 0 := Fin.ext (by omega)
  simp [hk, hx]

example : let x (k : Fin 3) := ((if k = 0 then (1 : ℝ) else 0) + (if k = 2 then 1 else 0)) / 2
    4 * x 0 * x 2 = 1 ∧ 4 * x 0 * x 1 = 0 := by
  constructor
  · have h := quadratic_cardinal_values 2 0 2 0 2 (by decide) (by decide)
    norm_num at h ⊢
  · norm_num

end QuadraticSimplexFejerTest
