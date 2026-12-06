/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Convex.NormalizeWeightsOrZero

/-! # Positive mass versus the zero row -/

open Convexity.StdSimplex

example : normalizeWeightsOrZero (fun k : Fin 2 => if k = 0 then 1 else 3) 1 = 3 / 4 := by
  norm_num [normalizeWeightsOrZero_eq_div, Fin.sum_univ_two]

example : normalizeWeightsOrZero (fun _ : Fin 2 => 0) 0 = 0 ∧
    normalizeWeights (fun _ : Fin 2 => 0) 0 = 1 / 2 := by
  norm_num [normalizeWeightsOrZero_eq_div, normalizeWeights]

example : (∑ k : Fin 2, normalizeWeightsOrZero (fun _ => 0) k) = 0 := by
  simp [normalizeWeightsOrZero_eq_div]
