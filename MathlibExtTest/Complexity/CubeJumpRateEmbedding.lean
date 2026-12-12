/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CubeJumpRateEmbedding
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (r : BoolCube n → ℝ) (atId : r (fun _ => true) = 0) (pos : ∀ d, 0 ≤ r d)
    (flat : ∀ S : Finset (Fin n), (1 : ℝ) = Real.exp (∑ d, r d*(cubeChi n S d-1))) :
    r = fun _ => 0 := by
  have v := (cube_jump_rate_embedding (fun _ : Finset (Fin n) => 1) (by simp) rfl).2 r
    ⟨atId,pos,flat⟩
  simpa using v
