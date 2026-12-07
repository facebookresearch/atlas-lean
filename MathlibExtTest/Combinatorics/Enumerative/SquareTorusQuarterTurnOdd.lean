/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.SquareTorusQuarterTurnOdd
import Mathlib.Tactic.FinCases

/-! # Regression tests for odd square-torus quarter-turn counts -/

namespace MetaMathlibExt

-- This is the order-four test permutation from `SquareGridQuarterTurnOdd`, with one fixed design.
private def fourCycle : Equiv.Perm (Fin 5) :=
  Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3

private theorem fourCycle_pow_four : fourCycle ^ 4 = 1 := by
  apply Equiv.ext
  intro i
  fin_cases i <;> decide +kernel

example : fourCycle ^ 2 ≠ 1 := by
  intro h
  exact (by decide +kernel : (fourCycle ^ 2) 0 ≠ (1 : Equiv.Perm (Fin 5)) 0) (DFunLike.congr_fun h 0)

-- On the singleton board, only the fixed tile design is possible.
example : torusShiftSum 1 1 (cellR 1) fourCycle = 1 := by
  rw [squareTorus_r_odd 1 fourCycle fourCycle_pow_four (by decide)]
  decide +kernel

example : torusShiftSum 1 1 (cellR3 1) fourCycle = 1 := by
  rw [squareTorus_r3_odd 1 fourCycle fourCycle_pow_four (by decide)]
  decide +kernel

-- There are nine shifts and 25 fixed tilings per shift, in both directions.
example : torusShiftSum 3 3 (cellR 3) fourCycle = 225 := by
  rw [squareTorus_r_odd 3 fourCycle fourCycle_pow_four (by decide)]
  decide +kernel

example : torusShiftSum 3 3 (cellR3 3) fourCycle = 225 := by
  rw [squareTorus_r3_odd 3 fourCycle fourCycle_pow_four (by decide)]
  decide +kernel

private abbrev Board := ZMod 3 × ZMod 3

private def shiftedR (c : Board) : Board := cellR 3 (c.1 + 1, c.2)

private def shiftedR3 (c : Board) : Board := cellR3 3 (c.1 + 1, c.2)

-- Seed the four-cycle through `(0, 0)` and use the fixed design everywhere else. Checking
-- the nine cells verifies equivariance for the nonzero shift without enumerating all tilings.
private def seededTiling (turn : Board → Board) (c : Board) : Fin 5 :=
  let seed : Board := (0, 0)
  if c = seed then 0 else if c = turn seed then 1 else if c = turn (turn seed) then 2
  else if c = turn (turn (turn seed)) then 3 else 4

example : ∀ c, seededTiling shiftedR (shiftedR c) = fourCycle (seededTiling shiftedR c) := by
  decide +kernel

example : ∀ c, seededTiling shiftedR3 (shiftedR3 c) = fourCycle (seededTiling shiftedR3 c) := by
  decide +kernel

end MetaMathlibExt
