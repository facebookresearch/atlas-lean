/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DynamicProgramming.LineKMedian.Block
meta import CSLibExt.Algorithms.Lean.DynamicProgramming.LineKMedian.Block
import Mathlib.Data.Fin.VecNotation

/-! An observed weighted median can differ from the ordinary median and from the midpoint. -/

namespace Cslib.Algorithms.Lean.LineKMedian.BlockTests

private def p : Fin 3 → ℤ := ![-4,0,4]
private def check : IO Unit := do
  let xs : List (Fin 3) := [0,1,2]
  unless blockMedian ![9,1,1] xs == some 0 && loss p ![9,1,1] xs (-4) == 12 do
    throw (IO.userError "heavy left endpoint")
  unless blockMedian (fun _ => 1) xs == some 1 && blockMedian (fun _ => 0) xs == some 0 &&
      blockMedian (fun _ : Fin 3 => 0) [] == none do throw (IO.userError "median boundary cases")
  unless blockMedian (fun _ => 1) ([0,2] : List (Fin 3)) == some 0 do
    throw (IO.userError "the lower observed median, not a synthetic midpoint")

#eval check

end Cslib.Algorithms.Lean.LineKMedian.BlockTests
