/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.EvenWalkEndpointCollision
public meta import MathlibExt.Complexity.EvenWalkEndpointCollision

import Mathlib.Tactic.NormNum
open WalkCollision
private def mix : Matrix Bool Bool ℚ := fun _ _ => 1/2
example : overlap mix 1 false true=1/2 := by norm_num [overlap,mix,Fintype.sum_bool]
example : overlap mix 0 false true=0 := by norm_num [overlap,Fintype.sum_bool,Matrix.one_apply]
