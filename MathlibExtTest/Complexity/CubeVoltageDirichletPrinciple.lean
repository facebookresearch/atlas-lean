/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CubeVoltageDirichletPrinciple
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (x y : BoolCube n) (ne : x≠y) (f : BoolCube n → ℝ)
    (center : (𝔼 z,f z)=0) (drop : f x-f y=1) :
    0 < boolTotalInfluence f := by
  have h := cube_voltage_dirichlet_principle x y ne
  have e := (h.2.2.2 f ⟨center,drop⟩).1
  rw [e]; exact add_pos_of_pos_of_nonneg (one_div_pos.mpr h.1) (boolTotalInfluence_nonneg _)
