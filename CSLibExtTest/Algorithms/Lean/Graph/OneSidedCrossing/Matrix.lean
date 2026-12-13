/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.OneSidedCrossing.Matrix
meta import CSLibExt.Algorithms.Lean.Graph.OneSidedCrossing.Matrix

/-! Strict inequalities exclude shared endpoints; parallel copies contribute separately. -/

namespace Cslib.Algorithms.Lean.OneSidedCrossing.TestsMatrix

private abbrev U : List ℕ := [6,3]
private abbrev W : List ℕ := [40,12,99]
private abbrev E : List (ℕ × ℕ) := [(6,12),(6,12),(3,40),(3,12),(6,40)]
private def check : IO Unit := do
  let C := lookup W (matrix U W E)
  unless C 40 12 == 2 && C 12 40 == 1 && C 99 40 == 0 do throw (IO.userError "pair multiplicity")
  unless value C W == 2 && value C [99,12,40] == 1 do throw (IO.userError "wrong orientation")
#eval check

end Cslib.Algorithms.Lean.OneSidedCrossing.TestsMatrix
