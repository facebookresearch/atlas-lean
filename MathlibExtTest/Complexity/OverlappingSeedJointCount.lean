/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.OverlappingSeedJointCount
public meta import MathlibExt.Complexity.OverlappingSeedJointCount

import Mathlib.Tactic
open SeedOverlap
example : joint (fun s _ : Bool => s) (fun s _ : Bool => s)=4 := by
  norm_num [joint,Fintype.sum_bool]
example : joint (fun _ u : Bool => u) (fun _ v : Bool => v)=2 := by
  norm_num [joint,Fintype.sum_bool]
