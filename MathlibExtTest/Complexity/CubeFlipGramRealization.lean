/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CubeFlipGramRealization
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (f : BoolCube n → ℝ) (i j : Fin n) :
    0 ≤ 𝔼 x, ((f x-f (flipCoord x i))/2) * ((f x-f (flipCoord x j))/2) := by
  have e := congrFun (congrFun ((@cube_flip_gram_realization n).1 f) i) j
  dsimp only at e; rw [e]; exact sum_nonneg (fun _ _ => sq_nonneg _)
