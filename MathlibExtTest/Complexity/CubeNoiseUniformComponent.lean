/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CubeNoiseUniformComponent
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example (x : BoolCube 4) : IsGreatest {a : ℝ | ∀ y : BoolCube 4,
    a/16 ≤ ∏ i,(1+(1/2:ℝ)*cubeVal (x i)*cubeVal (y i))/2} (1/16:ℝ) := by
  have h := (cube_noise_uniform_component 4 (1/2) (by norm_num)).1 x
  norm_num at h ⊢; exact h
