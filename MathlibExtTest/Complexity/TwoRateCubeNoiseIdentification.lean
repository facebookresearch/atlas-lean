/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TwoRateCubeNoiseIdentification
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example :
    let M := fun (f : BoolCube 3 → ℝ) x =>
      (1/2:ℝ)*boolNoiseOp 0 f x+(1-1/2:ℝ)*boolNoiseOp 1 f x
    let R := fun (S : Finset (Fin 3)) => boolFourierCoeff 3 (M (cubeChi 3 S)) S
    R {0,1} > R {0}^2 :=
  (two_rate_cube_noise_identification 0 1 (1/2) (by norm_num) ⟨by norm_num,by norm_num⟩).1
    |> sub_pos.mp
