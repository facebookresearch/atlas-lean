/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GaussLemniscateCompletion
import Mathlib.Tactic

#print axioms WeierstrassCurve.Affine.gauss_lemniscate_smooth_completion_point_correction

local instance : Fact (Nat.Prime 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩
local instance : NeZero (2 : ZMod 3) := ⟨by decide⟩
local instance : NeZero (2 : ZMod 5) := ⟨by decide⟩

open WeierstrassCurve.Affine in
/-- In characteristic three, $-1$ is not a square, so the two counts agree. -/
example : Nat.card (Point (⟨0,0,0,4,0⟩ : WeierstrassCurve.Affine (ZMod 3))) =
    Nat.card {v : ZMod 3 × ZMod 3 // v.1 ^ 2 + v.2 ^ 2 + v.1 ^ 2 * v.2 ^ 2 = 1} := by
  have h := (gauss_lemniscate_smooth_completion_point_correction (ZMod 3)).1
  have hs : ¬ IsSquare (-1 : ZMod 3) := by unfold IsSquare; decide
  simpa [hs] using h

open WeierstrassCurve.Affine in
/-- In characteristic five, $-1$ is a square, so the elliptic model has four extra points. -/
example : Nat.card (Point (⟨0,0,0,4,0⟩ : WeierstrassCurve.Affine (ZMod 5))) =
    Nat.card {v : ZMod 5 × ZMod 5 // v.1 ^ 2 + v.2 ^ 2 + v.1 ^ 2 * v.2 ^ 2 = 1} + 4 := by
  have h := (gauss_lemniscate_smooth_completion_point_correction (ZMod 5)).1
  have hs : IsSquare (-1 : ZMod 5) := ⟨2, by decide⟩
  simpa [hs] using h
