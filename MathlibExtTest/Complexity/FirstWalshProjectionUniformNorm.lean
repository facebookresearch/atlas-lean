/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.FirstWalshProjectionUniformNorm
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example : (𝔼 y : BoolCube 3, |∑ i, cubeVal (y i)|) = 3 / 2 := by
  have h := (first_walsh_projection_uniform_norm 3).1
  convert h using 1
  norm_num [sum_range_succ, Nat.choose]
