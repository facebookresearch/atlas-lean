/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Games.Go.PureEyeLeaf

@[expose] public section

/-! A raw leaf witness is checked as data and then supplies a strategy. No
expanded game-tree nodes appear in this fixture. -/
namespace Go.PureEyeLeafTests
open PureEyeLeaf
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

private def middle : Point 1 3 := (0, 1)
private def board : Board 1 3 := fun p => if p = middle then some .black else none
private def setup := State.fromBoard board .white
private def witness : Witness 1 3 where
  cores := [⟨middle, {middle}⟩]
  rooms := [{(0, 0)}, {(0, 2)}]

/-- Geometry, actual board liberties, exact history, C2 and area arithmetic
are checked directly. The full opponent strategy follows symbolically. -/
theorem middle_leaf_checked : check witness .black 5 setup = true := by decide

theorem middle_leaf_strategy : Nonempty ((Rules.sanko.playoutSpec rfl 1 3).Certificate .black
    (Outcome.ThresholdWin .black 5) setup setup.terminationRank) :=
  check_sound witness .black 5 setup middle_leaf_checked

private def oneRoom : Witness 1 3 := { witness with rooms := [{(0, 0)}] }
example : check oneRoom .black 1 setup = false := by decide

-- The interface deliberately enforces the paper's conservative C2 condition.
example : check witness .black 5 { setup with consecutivePasses := 1 } = false := by decide

#print axioms middle_leaf_strategy
end Go.PureEyeLeafTests
