/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Geometry.EmptyRectangle.Strips
meta import CSLibExt.Algorithms.Lean.Geometry.EmptyRectangle.Strips

/-! Only obstacles strictly between the vertical sides contribute active heights. -/

namespace AxisRectangle.TestsStrips
open AxisRectangle
open Cslib.Algorithms.Lean.EmptyRectangle

private def check : IO Unit := do
  let B : Frame ℚ := ((0,4),(0,5)); let P : Finset (ℚ × ℚ) := {(1,2),(2,3),(3,4),(2,9)}
  unless levels B P 1 3 == {0,3,5} && strip B P 1 3 == [((1,3),(0,3)),((1,3),(3,5))] do
    throw (IO.userError "strip boundary or exterior point")
  -- Raw strip calls preserve reversed sides; the public solver never uses such a pair.
  unless strip ((0,1),(0,1)) ∅ 1 0 == [((1,0),(0,1))] do
    throw (IO.userError "raw strip unexpectedly changed its side arguments")
#eval check

end AxisRectangle.TestsStrips
