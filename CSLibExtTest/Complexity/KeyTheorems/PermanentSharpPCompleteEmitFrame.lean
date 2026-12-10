/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Emit.FrameMachine

namespace MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Grid

/-! ### The framing map on small inputs -/

/-- Dimension `1` and the single entry `1`. -/
example : frameMap (unary 1 ++ [true]) = [true, true, false, true, true, false] := rfl

/-- Dimension `2` and the entries `1, 0, 0, 1`. -/
example : frameMap (unary 2 ++ [true, false, false, true]) =
    [true, false, true, true, false] ++ [true, true, false, false, false, true, true, false] :=
  rfl

/-- The specification agrees on a small instance. -/
example : frameMap (unary 2 ++ [true, false, false, true]) =
    frameEntries 2 [true, false, false, true] := frameMap_unary_append _ _

/-- The empty input reads as dimension `0` with no entries. -/
example : frameMap [] = [false] := rfl

/-- The framing map is not constant. -/
example : frameMap (unary 1 ++ [true]) ≠ frameMap (unary 1 ++ [false]) := by decide

end MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Grid
