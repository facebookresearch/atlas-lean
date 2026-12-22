/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CubeNoiseRowGram
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (x z : BoolCube n) (ne : x ≠ z) :
    (fun y : BoolCube n => ∏ i, (1+(1/2:ℝ)*cubeVal (x i)*cubeVal (y i))) ≠
      (fun y : BoolCube n => ∏ i, (1+(1/2:ℝ)*cubeVal (z i)*cubeVal (y i))) := by
  exact fun eq => ne (((cube_noise_row_gram (1/2) 0 x z).2.2.2.2 (by norm_num)).mp eq)
