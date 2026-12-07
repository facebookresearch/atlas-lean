/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Tests for Zielonka's recursive solver
-/
module

public import CSLibExt.Computability.Games.ZielonkaSolver

/-!
# Tests for Zielonka's recursive solver

The solver is evaluated by `decide` on three small encoded games:

* `twoGame` (as in the tests of `CSLibExt.Computability.Games.Encoded`): position `0` (even)
  moves to `1`, position `1` (odd) loops, priorities `0` and `1`. The maximal priority `1` is odd,
  its attractor for the odd player is the whole arena, and the first branch gives everything to
  the odd player.
* `islandGame`: two positions, each with only a loop, with priorities `2` and `1`. At the top the
  even player's attractor of `{0}` is `{0}`, the subgame on `{1}` is won by the odd player, so the
  second branch is taken and gives `{1}` to the odd player and `{0}` to the even player.
* `fourGame`: four positions, where the second branch is taken twice, once at the top and once in
  the subgame on `{1, 2, 3}`; the even player wins `{3}` (loop at priority `0`) and the odd player
  wins `{0, 1, 2}`.

The first three clauses of the specification `zielonka_solver_wanted` (outputs in the arena,
partition, recurrence) are checked for the solver as stated there.
-/

@[expose] public section

namespace Cslib.ZielonkaSolverWanted.Tests

open Cslib.Games

/-- Position `0` (even) moves to `1`, position `1` (odd) loops, priorities `0`, `1`. -/
def twoGame : EncodedParityGame 2 where
  owner v := decide (v = 1)
  move v w := decide (v = 0 ∧ w = 1 ∨ v = 1 ∧ w = 1)
  priority v := v.val

/-- The odd player wins the whole arena of `twoGame`. -/
example : zielonkaSolve twoGame Finset.univ = (∅, Finset.univ) := by decide

/-- Two positions with only loops, with priorities `2` and `1`. -/
def islandGame : EncodedParityGame 2 where
  owner _ := false
  move v w := decide (v = w)
  priority v := if v = 0 then 2 else 1

/-- The subgame left after the even player's attractor of `{0}` is `{1}`, which the odd player
wins, so the opponent's part is nonempty and the second branch is taken. -/
example : islandGame.attractorIn false (islandGame.maxPositionsIn Finset.univ) Finset.univ = {0} ∧
    zielonkaSolve islandGame {1} = (∅, {1}) := by decide

/-- The solver gives `{0}` to the even player and `{1}` to the odd player. -/
example : zielonkaSolve islandGame Finset.univ = ({0}, {1}) := by decide

/-- Four positions: `0` (even, priority `2`) moves to `1`; `1` (odd, priority `1`) moves to `0`
and `2`; `2` (odd, priority `1`) loops; `3` (even, priority `0`) moves to `2` and loops. -/
def fourGame : EncodedParityGame 4 where
  owner v := decide (v = 1 ∨ v = 2)
  move v w := decide ((v = 0 ∧ w = 1) ∨ (v = 1 ∧ (w = 0 ∨ w = 2)) ∨ (v = 2 ∧ w = 2) ∨
    (v = 3 ∧ (w = 2 ∨ w = 3)))
  priority v := if v = 0 then 2 else if v = 3 then 0 else 1

/-- In the subgame on `{1, 2, 3}` the odd player's maximal priority `1` is attracted only from
`{1, 2}`, the even player wins `{3}` there, and the second branch gives `{3}` to the even player. -/
example : zielonkaSolve fourGame {1, 2, 3} = ({3}, {1, 2}) := by decide

/-- On the whole arena the odd player's part `{1, 2}` of the subgame is nonempty, its attractor
for the odd player is `{0, 1, 2}`, and the solver gives `{3}` to the even player. -/
example : fourGame.attractorIn true {1, 2} Finset.univ = {0, 1, 2} ∧
    zielonkaSolve fourGame Finset.univ = ({3}, {0, 1, 2}) := by decide

/-- The first three clauses of `zielonka_solver_wanted` hold for the solver. -/
example :
    (∀ {n : ℕ} (G : EncodedParityGame n) (U : Finset (Fin n)),
      (zielonkaSolve G U).1 ⊆ U ∧ (zielonkaSolve G U).2 ⊆ U) ∧
    (∀ {n : ℕ} (G : EncodedParityGame n) (U : Finset (Fin n)),
      (zielonkaSolve G U).1 ∪ (zielonkaSolve G U).2 = U ∧
        ((zielonkaSolve G U).1 ∩ (zielonkaSolve G U).2) = ∅) ∧
    (∀ {n : ℕ} (G : EncodedParityGame n) (U : Finset (Fin n)) (_hU : U.Nonempty),
      let d := G.maxPriorityIn U
      let p := decide (d % 2 = 1)
      let M := G.maxPositionsIn U
      let A := G.attractorIn p M U
      let U' := U \ A
      let W' := zielonkaSolve G U'
      let Opp := if p then W'.1 else W'.2
      let B := G.attractorIn (!p) Opp U
      let U'' := U \ B
      let W'' := zielonkaSolve G U''
      (U' ⊂ U) ∧ (Opp ≠ ∅ → U'' ⊂ U) ∧
      (Opp = ∅ → zielonkaSolve G U = (if p then (∅, U) else (U, ∅))) ∧
      (Opp ≠ ∅ → zielonkaSolve G U =
        (W''.1 ∪ (if p then B else ∅), W''.2 ∪ (if p then ∅ else B)))) :=
  ⟨fun G U => zielonkaSolve_subset G U, fun G U => zielonkaSolve_partition G U,
    fun G U hU => zielonkaSolve_recurrence G U hU⟩

end Cslib.ZielonkaSolverWanted.Tests
