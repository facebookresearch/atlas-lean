/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.IntervalNeighborhoodMatching
meta import CSLibExt.Algorithms.Lean.Graph.IntervalNeighborhoodMatching

/-! Hall overloads, empty windows, and recognition on arbitrary adjacency lists. -/

namespace Cslib.Algorithms.Lean.IntervalNeighborhoodMatching.Tests

open Finset

private def lo (i : Fin 4) := [2,2,3,0].getD i.val 0
private def hi (i : Fin 4) := [3,2,3,5].getD i.val 0

-- Only two slots are available to the first three jobs, despite six slots in total.
example : (matching lo hi 6).card ≠ 4 := by
  intro full
  have no := ((full_iff_intervals lo hi 6).mp full).2 (2 : Fin 6) 3
  have demand : (confined lo hi (2 : Fin 6) 3).card = 3 := by decide
  have capacity : (Icc (2 : Fin 6) 3).card = 2 := by decide
  omega

private def lists (i : Fin 3) : List (Fin 3) :=
  if i = 0 then [2,0,1,0] else if i = 1 then [0] else [1,1]

private def check : IO Unit := do
  unless (matching lo hi 6).card == 3 && obstruction? lo hi 6 == some (.inr (2,3)) do
    throw (IO.userError "overloaded [2,3] with no global shortage")
  unless obstruction? (fun _ : Fin 2 => 4) (fun _ => 7) 3 == some (.inl 0) do
    throw (IO.userError "empty actual window after truncation")
  unless (obstruction? (fun _ : Fin 0 => 0) (fun _ => 0) 0).isNone do
    throw (IO.userError "empty job and slot sets")
  unless fromAdjacency lists == some {(1,0),(2,1),(0,2)} do
    throw (IO.userError "unsorted and repeated original neighbors")
  unless (fromAdjacency (fun _ : Fin 1 => ([0,2] : List (Fin 3)))).isNone do
    throw (IO.userError "a gap is not an extra edge")
  unless fromAdjacency (fun _ : Fin 1 => ([] : List (Fin 0))) == some ∅ do
    throw (IO.userError "empty row is interval-convex even without slots")

#eval check

end Cslib.Algorithms.Lean.IntervalNeighborhoodMatching.Tests
