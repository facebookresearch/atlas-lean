/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Convex.SimplexThreshold
import Mathlib.Tactic.NormNum

/-! A signed row projects to a nonvertex on the edge between the first two vertices. -/

example (z : EuclideanSpace ℝ (Fin 3)) (hz : WithLp.ofLp z ∈ stdSimplex ℝ (Fin 3)) :
    let x := WithLp.toLp 2 ![(1 : ℝ), 1/2, -(1/2)]
    let y := WithLp.toLp 2 ![(3/4 : ℝ), 1/4, 0]
    dist x y ^ 2 + dist y z ^ 2 ≤ dist x z ^ 2 := by
  apply EuclideanSpace.dist_sq_add_le_of_simplex_threshold _ _ _ (1/4)
  · intro i
    fin_cases i <;> norm_num [WithLp.toLp_apply]
  · norm_num [Fin.sum_univ_three]
  · exact hz
