/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.FiniteCubeJumpSemigroup
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

open Real

example {n : ℕ} (ds : List (BoolCube n × ℝ)) (nn : ∀ d∈ds,0≤d.2) (f : BoolCube n → ℝ) :
    let step := fun (d : BoolCube n × ℝ) (g : BoolCube n → ℝ) x =>
      (1+exp (-2*d.2*0))/2*g x+(1-exp (-2*d.2*0))/2*g (cubeMul x d.1)
    ds.foldr step f=f := (finite_cube_jump_semigroup ds nn).2.2.2.1 f
