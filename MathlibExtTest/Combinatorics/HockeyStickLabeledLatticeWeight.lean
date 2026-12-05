/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.HockeyStickLabeledLatticeWeight

/-! # Tests for the signed count of labeled lattice sequences -/

open Finset MetaMathlibExt

-- The empty shape contributes ten and the shape [2] contributes minus one.
example : (∑ α ∈ hockeyCompositions 2 1,
    ∑ _p ∈ labeledTableaux α 1 ×ˢ latticeSequences (3 + α.length) (2 - α.sum),
      hockeyCompositionSign α) = 9 :=
  (sum_sign_labeledLatticeSequences 2 0 1).trans (by decide)

-- Compute the unsigned control by shape cardinalities, without enumerating the
-- lattice maps for the empty shape (there are 3^5 before filtering).
example : (∑ α ∈ hockeyCompositions 2 1,
    (labeledTableaux α 1 ×ˢ latticeSequences (3 + α.length) (2 - α.sum)).card) = 11 := by
  calc
    _ = ∑ α ∈ hockeyCompositions 2 1, (α.map fun a => (1 : ℕ).choose (a - 1)).prod *
        (5 - α.sum + α.length).choose (2 - α.sum) := by
      exact sum_congr rfl fun α hα => card_labeledLatticeSequences 2 0 1 α hα
    _ = 11 := by decide

-- The nonempty shape really has negative weight; its lattice height is zero.
example : (∑ _p ∈ labeledTableaux [2] 1 ×ˢ latticeSequences 4 0, hockeyCompositionSign [2]) = -1 :=
  by decide
