/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.BooleanFunctions.OrientedCubeFaceSignObstructions
public meta import CSLibExt.Complexity.BooleanFunctions.OrientedCubeFaceSignObstructions

open FaceSwitch
private def both (x : Bool → Bool) : ℝ := if x true && x false then 1 else 0
example : square both true false (fun _ => false) false false=1 := by
  norm_num [square,both,Function.update]
example : square both true false (fun _ => false) true false= -1 := by
  norm_num [square,both,Function.update]
