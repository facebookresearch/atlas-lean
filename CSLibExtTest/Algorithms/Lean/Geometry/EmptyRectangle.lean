/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Geometry.EmptyRectangle
meta import CSLibExt.Algorithms.Lean.Geometry.EmptyRectangle

/-! Malformed bounds differ from a zero-area optimum; an empty catalog needs no cuts. -/

namespace AxisRectangle.TestsEmptyRectangle
open AxisRectangle
open Cslib.Algorithms.Lean.EmptyRectangle

private def check : IO Unit := do
  let B : Frame ℚ := ((-1,5),(-3,2))
  unless largest B {(9,0),(-1,0),(1,-3)} == some B do throw (IO.userError "exterior or side")
  unless largest ((1,0),(0,8)) ∅ == none &&
      largest ((1,1),(-2,7)) {(1,1)} == some ((1,1),(-2,7)) do
    throw (IO.userError "malformed versus flat")
#eval check

end AxisRectangle.TestsEmptyRectangle
