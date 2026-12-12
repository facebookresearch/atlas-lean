/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TranslatedCubeFrameBounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (h : BoolCube n → ℝ) (S : Finset (Fin n)) (hz : boolFourierCoeff n h S=0) :
    ¬ Function.Injective (fun f : BoolCube n → ℝ => boolConv f h) := by
  intro inj; exact ((translated_cube_frame_bounds h 0 1).2.mp inj S) hz
