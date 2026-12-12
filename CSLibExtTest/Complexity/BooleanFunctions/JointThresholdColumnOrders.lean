/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.BooleanFunctions.JointThresholdColumnOrders
public meta import CSLibExt.Complexity.BooleanFunctions.JointThresholdColumnOrders

open ThresholdRows
example : Fits (fun i j : Nat => decide (j<i)) id := ⟨id,by simp⟩
