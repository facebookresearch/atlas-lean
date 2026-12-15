/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SDE.UniformPartition
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Tactic.NormNum

open MetaMathlibExt.Probability.SDE.UniformPartition

namespace MathlibExtTest.Probability.SDE.UniformPartition

example : grid 6 3 2 = 4 := by norm_num [grid]

example : stepDelta (fun u : ℝ => 3 * u) 6 3 1 = 6 := by
  norm_num [stepDelta, grid]

-- The primitive also respects interval orientation.
example : primitive (fun _ : ℝ => (2 : ℝ)) (-3) = -6 := by
  norm_num [primitive, intervalIntegral.integral_const]

example : linearNoise (id : ℝ → ℝ) (fun _ => 3) id (fun _ => 2) 4 1 = 8 := by
  norm_num [linearNoise, stepDelta, grid, fderiv_id]

-- A nonzero increment enters the Hessian twice, with the Taylor coefficient and the weight.
example (θ : ℝ → ℝ) :
    quadraticNoise θ (fun _ => 3) id (fun _ => 2) 4 1 =
      iteratedFDeriv ℝ 2 θ 3 ![4, 4] := by
  norm_num [quadraticNoise, stepDelta, grid]

end MathlibExtTest.Probability.SDE.UniformPartition
