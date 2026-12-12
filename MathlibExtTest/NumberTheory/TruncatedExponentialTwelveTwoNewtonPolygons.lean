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
