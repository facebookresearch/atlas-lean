/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.StrictCubeHarrisEquality
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (f g : BoolCube n → ℝ) (hf : Monotone f) (hg : Monotone g) (i : Fin n)
    (x y : BoolCube n) (fx : f (flipCoord x i)≠f x) (gy : g (flipCoord y i)≠g y) :
    (𝔼 z,f z)*(𝔼 z,g z)≠(𝔼 z,f z*g z) := by
  intro eq; have h := (strict_cube_harris_equality f g hf hg).2.mp (sub_eq_zero.mpr eq.symm)
  exact h i ⟨⟨x,fx⟩,y,gy⟩
