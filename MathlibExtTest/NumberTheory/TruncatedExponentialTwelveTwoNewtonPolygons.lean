/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TruncatedExponentialTwelveTwoNewtonPolygons

open MetaMathlibExt Polynomial Finset

example : let F : ℚ[X] := ∑ i ∈ range 13, C (i.factorial : ℚ)⁻¹ * X ^ i
    ((9 : ℝ), (-4 : ℝ)) ∈ convexHull ℝ (Set.range (fun i : Fin 13 ↦
      ((i.val : ℝ), (padicValRat 3 (F.coeff i.val) : ℝ)))) := by
  have H := (truncated_exponential_twelve_two_newton_polygons 9 (by norm_num) (by norm_num)).2.1
  convert H using 2; norm_num

-- The full lower-bound conclusions on the first edges (at `x = 1`), at the breakpoints `8` and
-- `9`, and on the second edges (at `x = 10`), for both primes.
example : let F : ℚ[X] := ∑ i ∈ range 13, C (i.factorial : ℚ)⁻¹ * X ^ i
    let H (p : ℕ) := convexHull ℝ (Set.range (fun i : Fin 13 ↦
      ((i.val : ℝ), (padicValRat p (F.coeff i.val) : ℝ))))
    IsLeast {y : ℝ | ((1 : ℝ), y) ∈ H 2} (-7/8) ∧ IsLeast {y : ℝ | ((1 : ℝ), y) ∈ H 3} (-4/9) ∧
    IsLeast {y : ℝ | ((8 : ℝ), y) ∈ H 2} (-7) ∧ IsLeast {y : ℝ | ((9 : ℝ), y) ∈ H 3} (-4) ∧
    IsLeast {y : ℝ | ((10 : ℝ), y) ∈ H 2} (-17/2) ∧
    IsLeast {y : ℝ | ((10 : ℝ), y) ∈ H 3} (-13/3) := by
  intro F H
  have h1 := truncated_exponential_twelve_two_newton_polygons 1 (by norm_num) (by norm_num)
  have h8 := (truncated_exponential_twelve_two_newton_polygons 8 (by norm_num) (by norm_num)).1
  have h9 := (truncated_exponential_twelve_two_newton_polygons 9 (by norm_num) (by norm_num)).2
  have h10 := truncated_exponential_twelve_two_newton_polygons 10 (by norm_num) (by norm_num)
  rw [ite_eq_left (by norm_num), ite_eq_left (by norm_num)] at h1
  rw [ite_eq_left (by norm_num)] at h8 h9
  rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num)] at h10
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · convert h1.1 using 1; norm_num
  · convert h1.2 using 1; norm_num
  · convert h8 using 1; norm_num
  · convert h9 using 1; norm_num
  · convert h10.1 using 1; norm_num
  · convert h10.2 using 1; norm_num
