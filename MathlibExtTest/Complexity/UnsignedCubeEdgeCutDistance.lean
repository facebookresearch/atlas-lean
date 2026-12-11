/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.UnsignedCubeEdgeCutDistance
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (f : BoolCube n → ℝ) (x : BoolCube n) (i : Fin n) (A : Finset (BoolCube n))
    (inside : x∈A) (outside : flipCoord x i∉A) :
    let g := fun y => if y∈A then -f y else f y
    (|g x-g (flipCoord x i)|-|f x-f (flipCoord x i)|)^2 =
      4*min (f x^2) (f (flipCoord x i)^2) := by
  simpa [filter_singleton,inside,outside] using (unsigned_cube_edge_cut_distance f {(x,i)}).1 A
