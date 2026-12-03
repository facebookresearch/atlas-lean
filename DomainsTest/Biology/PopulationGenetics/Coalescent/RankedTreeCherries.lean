/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.Coalescent.RankedTreeCherries

open MathlibExt.Biology.PopulationGenetics.Coalescent RankedTreeCherries

-- This test module exports no declarations.
set_option linter.privateModule false

-- The series starts at two leaves; the one-leaf tree is not assigned a term.
example : PowerSeries.coeff 0 series = 0 := by simp [series]
example : PowerSeries.coeff 1 series = 0 := by simp [series]

-- The ranked comb has twice the mass of the balanced shape. Uniform ranked shapes would
-- instead give one half each; the uniform unrooted four-leaf model always has two cherries.
set_option maxRecDepth 32768 in
example : mass 4 1 = 2 / 3 ∧ mass 4 2 = 1 / 3 := by decide +kernel

example : mass 1 0 = 1 ∧ mass 2 1 = 1 ∧ mass 2 0 = 0 ∧ mass 3 1 = 1 := by decide +kernel

-- At four leaves the joint equality test compares the entire ranked shapes.
example : coincidence 2 = 1 ∧ coincidence 3 = 1 ∧ coincidence 4 = 5 / 9 := by decide +kernel

-- Two five-leaf histories first form cherries {0,1} and {2,3}. Next either merge those
-- cherries with each other or merge the first cherry with leaf 4.
private def pair {n : ℕ} (a b : Fin n) (hab : a ≠ b) : LineagePair n :=
  ⟨{a, b}, Finset.card_pair hab⟩

private def fiveLeaves (mergeCherries : Bool) : RankedHistory 5
  | ⟨0, _⟩ => pair (n := 5) 0 1 (by decide)
  | ⟨1, _⟩ => pair (n := 4) 1 2 (by decide)
  | ⟨2, _⟩ => if mergeCherries then pair (n := 3) 0 1 (by decide) else pair (n := 3) 0 2 (by decide)
  | ⟨3, _⟩ => pair (n := 2) 0 1 (by decide)
  | ⟨k + 4, hk⟩ => False.elim (by omega)

example : (fiveLeaves true).cherries = 2 ∧ (fiveLeaves false).cherries = 2 := by decide +kernel

example : (fiveLeaves true).rankedTreeShape ≠ (fiveLeaves false).rankedTreeShape := by
  intro h
  exact (by decide +kernel : (fiveLeaves true).fMatrix ≠ (fiveLeaves false).fMatrix)
    (congrArg RankedTreeShape.fMatrix h)

example : ((PowerSeries.coeff 4 series).coeff 2 : ℝ) = 1 / 3 := by
  rw [coeff_series 4 2 (by decide), randomJoining_cherries,
    show mass 4 2 = 1 / 3 by decide +kernel]
  norm_num
