/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.BooleanFunctions.LimitedBreakagePivotSlack
public meta import CSLibExt.Complexity.BooleanFunctions.LimitedBreakagePivotSlack

open BreakPivot
example : Wins 2 1 3 := Or.inr ⟨1,by decide,by decide,le_rfl,
  Or.inr ⟨1,by decide,by decide,le_rfl,le_rfl⟩⟩
