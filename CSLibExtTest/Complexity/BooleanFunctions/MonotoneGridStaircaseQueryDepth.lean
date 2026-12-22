/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.BooleanFunctions.MonotoneGridStaircaseQueryDepth
public meta import CSLibExt.Complexity.BooleanFunctions.MonotoneGridStaircaseQueryDepth

open StairRead
#guard (path (fun i j => decide (2≤i+j)) 0 3 3).length == 5

example : Legal 2 3 [true,false,true,false] := by simp [Legal]
example : ¬Legal 2 3 [true,true,true,false] := by simp [Legal]
