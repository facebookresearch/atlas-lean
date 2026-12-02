/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.LevelRookBlockPartition
import MathlibExt.Combinatorics.Enumerative.LevelRookZoneFactors
import MathlibExt.Combinatorics.Enumerative.LevelRookLevelNumbers
import MathlibExt.Combinatorics.Enumerative.LevelRookPolynomial
import MathlibExt.Combinatorics.Enumerative.LevelRookZoneFactorization
import MathlibExt.Combinatorics.Enumerative.LevelRookLevelFactorization

/-! # Tests of the level-rook partition, zone, and level-number interfaces -/

open Finset MetaMathlibExt

-- The two members of this cancellation block have different row occupancies.
-- The moved rook stays in its original column and level.
example :
    ({(0, 0), (1, 2), (2, 3)} : Finset (ℕ × ℕ)) ∈
      filePlacementBlock 2 [1, 3, 4] {(0, 0), (1, 2), (2, 2)} 1 (1, 2) := by
  decide

example :
    ∃ l c, IsChosenLevelAndLeftmost 2 ({(0, 0), (1, 2), (2, 2)} : Finset (ℕ × ℕ)) l c :=
  exists_chosenLevelAndLeftmost (b := [1, 3, 4]) (by decide) (by decide)

example :
    ({(0, 0), (1, 2), (2, 3)} : Finset (ℕ × ℕ)).card =
      ({(0, 0), (1, 2), (2, 2)} : Finset (ℕ × ℕ)).card :=
  filePlacementBlock_card_eq (b := [1, 3, 4]) (m := 2) (l := 1) (c₀ := (1, 2))
    (by decide) (by decide)

-- Independently evaluated level numbers: five cells in the bottom level,
-- three in the upper level, and eight cells in the whole board.
example :
    ((ferrersBoardCells [1, 3, 4]).filter fun c => c.2 / 2 = 0).card = 5 ∧
    ((ferrersBoardCells [1, 3, 4]).filter fun c => c.2 / 2 = 1).card = 3 ∧
    (ferrersBoardCells [1, 3, 4]).card = 8 := by
  decide

-- Zero columns and zero ambient levels are allowed.
example : (ferrersBoardCells []).card =
    ∑ l ∈ range 0, ((ferrersBoardCells []).filter fun c => c.2 / 2 = l).card :=
  ferrersBoardCells_card_eq_sum_levels 2 (by decide) [] 0 (by simp)

-- Without the n-level height bound, one column of height two at m = 1
-- has two cells, but its sole indexed level has only one.
example :
    (ferrersBoardCells [2]).card = 2 ∧
    (∑ l ∈ range 1, ((ferrersBoardCells [2]).filter fun c => c.2 / 1 = l).card) = 1 := by
  decide

-- A nonsingleton board requires the zone correction: its two-cell file
-- placement has weight -1, while no two level rooks can be placed.
example : weightedFileNumber 2 [1, 1] 2 = -1 ∧ levelRookNumber 2 [1, 1] 2 = 0 := by
  decide

example : levelRookPolynomial 2 [1, 1] 1 = 1 ∧ levelRookZoneProduct 2 [1, 1] 1 = 1 := by
  decide

-- The prefix includes the completed lower zone and the first column of the final zone.
example : levelRookZonePrefix 2 [0, 1, 3, 3] 5 = 60 := by
  decide

private def cornerBoardHeight (i : ℕ) : ℕ := ([0, 0, 2, 4] : List ℕ).getD i 0

-- The height-zero run ends at index 1. The column of height 4 is on the top boundary.
example : ferrersLastCorners 4 cornerBoardHeight = ({1, 2} : Finset ℕ) := by
  decide

example : ferrersOccupiedLevels 4 cornerBoardHeight = ({0, 2} : Finset ℕ) := by
  decide

-- Occupying an incomplete top level excludes its remainder, rather than m rows.
example : (levelRookAvailableRows 2 {(0, 2)} 3).card = 2 := by
  decide

#print axioms MetaMathlibExt.sum_nonrook_filePlacementWeight
#print axioms MetaMathlibExt.levelRookNumber_factorization_of_singleton
#print axioms MetaMathlibExt.weightedFileNumber_eq_levelRookNumber_of_singleton
#print axioms MetaMathlibExt.singleton_zone_factor_eq
#print axioms MetaMathlibExt.ferrers_level_card_succ_le
#print axioms MetaMathlibExt.ferrersBoardCells_card_eq_sum_levels
#print axioms MetaMathlibExt.levelRookAvailableRows_card
#print axioms MetaMathlibExt.levelRookPolynomial_append
#print axioms MetaMathlibExt.levelRookOccupiedPolynomial_append
#print axioms MetaMathlibExt.levelRook_zone_invariant
#print axioms MetaMathlibExt.levelRookNumber_factorization_zones
#print axioms MetaMathlibExt.ferrersBoundary_modified_prod
#print axioms MetaMathlibExt.levelRookNumber_factorization_levels
