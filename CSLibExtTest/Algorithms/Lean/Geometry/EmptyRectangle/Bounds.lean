/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Geometry.EmptyRectangle.Bounds
meta import CSLibExt.Algorithms.Lean.Geometry.EmptyRectangle.Bounds

/-! Duplicate input rows collapse before counting the strip enumeration. -/

namespace AxisRectangle.TestsBounds
open AxisRectangle
open Cslib.Algorithms.Lean.EmptyRectangle

private def check : IO Unit := do
  let B : Frame ℚ := ((0,5),(0,4))
  unless (strip B {(1,2),(2,2),(3,2)} 0 5).length == 2 do throw (IO.userError "row count")
#eval check

end AxisRectangle.TestsBounds
