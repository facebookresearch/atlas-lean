/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Words.PeriodicTextSubsequenceCursorDrift
public meta import MathlibExt.Combinatorics.Words.PeriodicTextSubsequenceCursorDrift

open RepeatCursor
private def text (i : Nat) : Bool := i%2=1
example : Fits text 0 [true,false,true] 4 := by
  exact ⟨1,by decide,rfl,2,by decide,rfl,3,by decide,rfl,(show 4 ≤ 4 from le_rfl)⟩
