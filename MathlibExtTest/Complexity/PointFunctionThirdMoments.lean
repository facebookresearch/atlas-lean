/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.PointFunctionThirdMoments
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example (a : BoolCube 3) :
    let f := fun x : BoolCube 3 => if x = a then (-1 : ℝ) else 1
    (𝔼 x, (∑ i : Fin 3, if f (flipCoord x i) ≠ f x then (1 : ℝ) else 0)^3) -
      (∑ S : Finset (Fin 3), (S.card : ℝ)^3 * boolFourierCoeff 3 f S^2) = 3 / 8 := by
  simpa using (point_function_third_moments a).2.2.1.trans (by norm_num)
