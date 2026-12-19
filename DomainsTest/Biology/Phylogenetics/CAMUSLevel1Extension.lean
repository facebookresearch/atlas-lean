/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.CAMUSLevel1Extension

/-! # Checks for the CAMUS subtree recurrence -/

@[expose] public section

namespace Phylogenetics.CAMUS.Test

private def constraint : FreeMagma Nat :=
  ((.of 0 * (.of 1 * (.of 2 * .of 3))) * .of 4 : FreeMagma Nat)

private def ac_bd : Nat × Nat × Nat × Nat := (0, 2, 1, 3)

-- The outer E-to-C arc and the nested B-to-D arc each display AC|BD on their own.
example : arcScore constraint [ac_bd] ([true], [false, true, true, false]) = 1 := by decide
example : arcScore constraint [ac_bd] ([false, true, false], [false, true, true, true]) = 1 := by
  decide

-- A quartet already displayed by the constraint tree has zero new credit.
example : arcScore constraint [(0, 1, 2, 3)] ([true], [false, true, true, false]) = 0 := by
  decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
example : ((optimize constraint [ac_bd]).map (arcScore constraint [ac_bd])).sum = 1 := by decide

-- Reversing ∉ to ∈ can select a subdivision vertex, which has no entry in the paper's table M.
-- Looking up the original child below that vertex gives 2; the published off-cycle rule gives 1.
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
example : (let vs := nodes constraint []
    let f := arcScore constraint [ac_bd]
    weight f (bestTable f (rows false vs) vs.reverse [])) = 2 := by decide

-- The returned network attains the upper bound for the independent displayed-tree objective.
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
example : displayedScore constraint [ac_bd] (optimize constraint [ac_bd]) = 1 ∧
    ∀ es, displayedScore constraint [ac_bd] es ≤ 1 := by
  exact ⟨by decide, fun es => displayedScore_le_length constraint [ac_bd] es⟩

-- A donor at its own nonroot target is the ghost-lineage case of equation (5).
example : hanging true [false, true] [false, true] [false, true, true, false] =
    [[false, true, false], [false, true, true, true], [false, true, true, false]] := by decide
example : arcScore constraint [ac_bd] ([false, true], [false, true, true, false]) = 1 := by
  decide

private def twoGalls : FreeMagma Nat :=
  (((.of 0 * .of 1) * (.of 2 * .of 3)) * ((.of 4 * .of 5) * (.of 6 * .of 7)) : FreeMagma Nat)

private def disjointArcs : List (List Bool × List Bool) :=
  [([false, false, false], [false, true, false]), ([true, false, false], [true, true, false])]

-- Four switches, two distinct quartets, three observations. Counting trees instead of
-- observations, or ignoring the multiplicity of AC|BD, gives the wrong score.
example : displayedScore twoGalls [ac_bd, ac_bd, (4, 6, 5, 7)] disjointArcs = 3 := by decide
example : (disjointArcs.map (arcScore twoGalls [ac_bd, ac_bd, (4, 6, 5, 7)])).sum = 3 := by
  decide

end Phylogenetics.CAMUS.Test
