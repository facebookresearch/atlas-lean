/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.TreeInducedMatching.Join
meta import CSLibExt.Algorithms.Lean.Graph.TreeInducedMatching.Join

/-! Three different witnesses for three boundary conditions on one rooted path. -/

namespace Cslib.Algorithms.Lean.TreeInducedMatching.JoinTests

private def path : FreeMagma (Fin 4) := .of 0 * (.of 1 * (.of 2 * .of 3))
private def costs (e : Sym2 (Fin 4)) : ℕ := if e = s(0, 1) then 9 else if e = s(1, 2) then 6 else 2

example : Proper path := by simp [path,Proper,verts]

private def check : IO Unit := do
  let row := table costs path
  unless row.any == (9,{s(0, 1)}) && row.avoid == (6,{s(1, 2)}) && row.far == (2,{s(2, 3)}) do
    throw (IO.userError "root unrestricted, unused, and clear require different witnesses")

  -- The first and last 0 in this path expression denote the same vertex. Treating
  -- them as disjoint pieces selects two original edges that meet at that vertex.
  let repeated : FreeMagma (Fin 4) := .of 0 * (.of 1 * (.of 2 * (.of 3 * .of 0)))
  let weight := fun e : Sym2 (Fin 4) => if e = s(0, 1) ∨ e = s(0, 3) then 1 else (0 : ℕ)
  unless (table weight repeated).any == (2, {s(0, 1), s(0, 3)}) do
    throw (IO.userError "the table cannot certify a join with repeated vertex labels")

#eval check

end Cslib.Algorithms.Lean.TreeInducedMatching.JoinTests
