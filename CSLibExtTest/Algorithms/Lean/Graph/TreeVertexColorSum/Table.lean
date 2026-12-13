/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.TreeVertexColorSum.Table
meta import CSLibExt.Algorithms.Lean.Graph.TreeVertexColorSum.Table
import Mathlib.Data.Fin.VecNotation

/-! A tied best color must still have a different compatible backup. -/

namespace Cslib.Algorithms.Lean.TreeVertexColorSum.TableTests

private def path : List (Fin 3 × Fin 3) := [(2,1),(1,0)]
private def costs (x : Fin 3) : Vector ℕ 3 :=
  if x = 1 then #v[0,0,9] else #v[0,8,9]

example : LeafOrder 0 path := by simp [path,LeafOrder,support]

private def check : IO Unit := do
  let (k,c) := eliminate 0 path (Vector.ofFn costs)
  unless k == 0 && (List.finRange 3).map c == [0,1,0] do
    throw (IO.userError "tied center colors cannot collide with either leaf")
  let (_,d) := eliminate 0 path (Vector.replicate 3 #v[0,0])
  unless d 0 != d 1 && d 1 != d 2 do throw (IO.userError "two-color tie")

#eval check

end Cslib.Algorithms.Lean.TreeVertexColorSum.TableTests
