/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.BooleanFunctions.UpwardPivotDegreeReconstruction
public meta import CSLibExt.Complexity.BooleanFunctions.UpwardPivotDegreeReconstruction

open UpDegree
example : degree (fun _ : Finset Bool => (1:ℚ)) ∅=0 := by simp [degree]
