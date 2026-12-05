/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.FerrersBoundary

/-! # Tests of boundary ranks and corners in square Ferrers diagrams -/

open Finset MetaMathlibExt

-- On the three columns this gives the heights (0, 2, 2).
private def columnHeight (i : ℕ) : ℕ := if i = 0 then 0 else 2

example : ferrersPrefixCount 3 columnHeight 0 = 1 ∧
    ferrersPrefixCount 3 columnHeight 1 = 1 ∧ ferrersPrefixCount 3 columnHeight 2 = 3 := by
  decide

example : ferrersLastCorners 3 columnHeight = ({0, 2} : Finset ℕ) := by
  decide

example : ferrersOccupiedLevels 3 columnHeight = ({0, 2} : Finset ℕ) := by
  decide

-- The horizontal and vertical rank lists each contain exactly one rank of -1.
example :
    ((range 3).filter fun l => (ferrersPrefixCount 3 columnHeight l : ℤ) - l - 1 = -1).card =
      1 := by
  rw [← ferrersBoundary_fiber_card 3 columnHeight
    (by
      intro i j hij _
      unfold columnHeight
      split <;> split <;> omega)
    (by
      intro i _
      unfold columnHeight
      split <;> decide) (-1)]
  decide

private def topBoundaryHeight (i : ℕ) : ℕ := ([0, 0, 2, 4] : List ℕ).getD i 0

-- Height 4 reaches the top boundary and is omitted from the corner pairings.
example : ferrersLastCorners 4 topBoundaryHeight = ({1, 2} : Finset ℕ) ∧
    ferrersOccupiedLevels 4 topBoundaryHeight = ({0, 2} : Finset ℕ) := by
  decide

#print axioms MetaMathlibExt.ferrersBoundary_prod
#print axioms MetaMathlibExt.ferrersBoundary_modified_prod
