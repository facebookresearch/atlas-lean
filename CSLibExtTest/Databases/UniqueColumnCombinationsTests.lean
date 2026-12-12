/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Databases.UniqueColumnCombinations

/-! # Realizing difference hypergraphs in small relations -/

namespace Cslib.Databases.UniqueColumnCombinationsTests

open UniqueColumnCombinations

private def edges : Finset (Finset (Fin 3)) := {{0, 1}, {1, 2}}

-- Two overlapping edges need only three rows; the cross difference is not an extra minimal edge.
example : (relationOf edges).card = 3 := by decide

example : minimalMembers (differenceFamily (relationOf edges)) = (edges : Set (Finset (Fin 3))) :=
  minimal_differences_relationOf_eq edges (by decide) (by decide)

-- In this relation the minimal uniques are precisely the minimal hitting sets of the two edges.
example : minimalMembers {X | UniqueOn (relationOf edges) X} =
    minimalMembers {X | Hits (edges : Set (Finset (Fin 3))) X} := by
  rw [minimal_uniques_eq_minimal_transversals,
    minimal_differences_relationOf_eq edges (by decide) (by decide)]

-- The empty edge family is realized by a singleton relation, which has no distinct pair of rows.
example : (relationOf (∅ : Finset (Finset (Fin 3)))).card = 1 := by decide

example : minimalMembers (differenceFamily (relationOf (∅ : Finset (Finset (Fin 3))))) =
    ((∅ : Finset (Finset (Fin 3))) : Set (Finset (Fin 3))) :=
  minimal_differences_relationOf_eq ∅ (by decide) (by decide)

end Cslib.Databases.UniqueColumnCombinationsTests
