/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.NearMinimalBoundaryPredictor
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example (f : BoolCube 4 → ℝ) (h : ∀ x, f x = 1 ∨ f x = -1) (m : (𝔼 x, f x) = 0)
    (i : boolTotalInfluence f ≤ 1) := near_minimal_boundary_predictor (by decide : 0 < 4)
  f h m 0 (by norm_num) (by simpa using i)
