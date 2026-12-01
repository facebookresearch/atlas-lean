/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Fintype.Fin
import MathlibExt.Combinatorics.Enumerative.RascalBinomialSum
import MathlibExt.Combinatorics.Enumerative.RascalSubsetCount

/-! # Regression tests for the restricted-subset interpretation of generalized Rascal numbers -/

namespace MathlibExt.Combinatorics.Enumerative.RascalNumbersWanted

private def restrictedSubsets (j n k : ℕ) : Finset (Finset (Fin n)) :=
  ((Finset.univ : Finset (Fin n)).powersetCard k).filter
    (fun s => (s.filter (fun i => i.val < n - k)).card ≤ j)

-- With no small elements, both entries must come from the two large elements.
example : restrictedSubsets 0 4 2 = {{2, 3}} := by decide

-- The cutoff is strict: 2 is already a large element.
example : restrictedSubsets 1 4 2 = {{0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}} := by decide

-- Of the ten pairs, omit the three consisting of two small elements.
example : (restrictedSubsets 1 5 2).card = 7 := by decide

example : (rascalGen 1 2 5 : ℤ) = 7 := by
  rw [rascalGen_eq_sum 1 5 2 (by decide)]
  decide

-- A bound above the subset size admits all ten pairs; oversize subsets never occur.
example : (restrictedSubsets 3 5 2).card = 10 := by decide

example : restrictedSubsets 2 2 3 = ∅ := by decide

example : rascalGen 1 2 5 = (restrictedSubsets 1 5 2).card := by
  rw [rascalGen_eq_card_subset]
  exact Nat.subtype_card _ (by simp [restrictedSubsets])

end MathlibExt.Combinatorics.Enumerative.RascalNumbersWanted
