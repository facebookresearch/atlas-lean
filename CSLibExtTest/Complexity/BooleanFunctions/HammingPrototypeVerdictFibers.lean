/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.BooleanFunctions.HammingPrototypeVerdictFibers
public meta import CSLibExt.Complexity.BooleanFunctions.HammingPrototypeVerdictFibers

open ProtoChoice
#guard distance (fun _ : Bool => false) (fun _ => true) == 2
example : ¬accepts (fun _ : Bool => false) (fun _ => true) id := by unfold accepts distance; decide
