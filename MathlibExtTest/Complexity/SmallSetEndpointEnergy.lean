/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SmallSetEndpointEnergy
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (f : BoolCube n → ℝ) (hf : ∀ x, f x = 0 ∨ f x = 1)
    (half : (𝔼 x, f x) = 1 / 2) : Real.log 2 ≤ boolTotalInfluence (fun x => 1-2*f x) := by
  have b := (small_set_endpoint_energy f hf).2
  rw [half] at b
  norm_num at b
  exact b
