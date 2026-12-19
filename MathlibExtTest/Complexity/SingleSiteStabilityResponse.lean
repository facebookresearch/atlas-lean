/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SingleSiteStabilityResponse
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (f : BoolCube n → ℝ) (z : BoolCube n) (h : f z = 1 ∨ f z = -1) :
    boolNoiseStab 1 (fun x => f x+(if x=z then -2*f z else 0)) ≤ boolNoiseStab 1 f := by
  apply (single_site_stability_response f z 1).2 h |>.mpr
  rw [boolNoiseOp_one]; rcases h with e|e <;> rw [e] <;> norm_num
