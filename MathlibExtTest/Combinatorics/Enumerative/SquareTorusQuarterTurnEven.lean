/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.SquareTorusQuarterTurnEven

/-! # Checks of the even square torus quarter-turn counts -/

open MetaMathlibExt

private abbrev Cell := ZMod 2 × ZMod 2

-- Use the coordinate formulas from the problem, not the library's cell-map definitions.
private abbrev forward (c : Cell) : Cell := (-1 - c.2, c.1)
private abbrev inverse (c : Cell) : Cell := (c.2, -1 - c.1)

private abbrev countAt {T : Type} [Fintype T] [DecidableEq T] (turn : Cell → Cell)
    (v : Cell) (σ : Equiv.Perm T) : ℕ :=
  (Finset.univ.filter fun F : Cell → T => ∀ c, F (turn (c + v)) = σ (F c)).card

private abbrev swapTiles : Equiv.Perm (Fin 4) := Equiv.swap 0 1

private abbrev cycleTiles : Equiv.Perm (Fin 4) :=
  Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3

-- The unshifted forward turn has four choices. With shift (1,0) the forward turn
-- has two fixed cells and one two-cycle, giving 2² × 4 = 16 choices.
example : countAt forward (0, 0) swapTiles = 4 ∧ countAt forward (1, 0) swapTiles = 16 := by
  decide +kernel

-- Compute both fibers at a nonzero shift, without transporting tilings between them.
example : countAt inverse (1, 0) swapTiles = 16 ∧ countAt forward (0, 1) swapTiles = 16 := by
  decide +kernel

-- With two unchanged designs, two shifts have two tilings and two have eight.
example : (∑ v : Cell, countAt inverse v (1 : Equiv.Perm Bool)) = 20 := by
  decide +kernel

-- A design four-cycle allows four tilings on a cell four-cycle and none when
-- the cell map has fixed cells. The four shifts contribute 4, 0, 0, 4.
example : (∑ v : Cell, countAt inverse v cycleTiles) = 8 := by
  decide +kernel

-- Clients of the formulas keep the library's counting definitions opaque.
example : 2 * torusShiftSum 2 2 (cellR 2) swapTiles =
    4 * (4 + tileFixedCount swapTiles 1 ^ 2 * tileFixedCount swapTiles 2) := by
  simpa using squareTorus_r_even 2 swapTiles (by decide +kernel) (by decide)

example : 2 * torusShiftSum 2 2 (cellR3 2) (1 : Equiv.Perm Bool) =
    4 * (2 + tileFixedCount (1 : Equiv.Perm Bool) 1 ^ 2 *
      tileFixedCount (1 : Equiv.Perm Bool) 2) := by
  simpa using squareTorus_r3_even 2 (1 : Equiv.Perm Bool) (by simp) (by decide)

example : 2 * torusShiftSum 2 2 (cellR3 2) cycleTiles =
    4 * (4 + tileFixedCount cycleTiles 1 ^ 2 * tileFixedCount cycleTiles 2) := by
  simpa using squareTorus_r3_even 2 cycleTiles (by decide +kernel) (by decide)
