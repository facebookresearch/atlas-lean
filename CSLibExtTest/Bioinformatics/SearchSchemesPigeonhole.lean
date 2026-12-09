/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.SearchSchemesPigeonhole

/-!
# Tests for the losslessness checker and the exact-seed criteria

The checker enumerates ten admissible distributions for two errors on three parts, and reports
precisely the missing distribution when the middle-first search is removed. In the edit example
a deletion shifts the exact seed one place left of its pattern offset.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Cslib.Bioinformatics.Indexing.SearchSchemes

open Cslib.Algorithms.Lean
open Cslib.Bioinformatics.Filtering.CircularFragmentFilter

example : (errorDistributions 0 7).length = 1 := by decide
example : (errorDistributions 3 0).map List.ofFn = [[0, 0, 0]] := by decide
example : (errorDistributions 3 2).length = 10 := by decide

example : (uncoveredDistributions 2 [exampleSearch₁, exampleSearch₂]).map List.ofFn =
    [[1, 0, 1]] := by decide

example : uncoveredDistributions 2 [exampleSearch₁, exampleSearch₂, exampleSearch₃] = [] := by
  decide

example : IsSearchScheme 2 {s | s ∈ [exampleSearch₁, exampleSearch₂, exampleSearch₃]} :=
  (uncoveredDistributions_eq_nil_iff _).1 (by decide)

-- The zero vector fits the only search for budget zero; a positive error count does not.
example : (pigeonholeSearch 0 0).Accepts ![0] ∧ ¬(pigeonholeSearch 0 0).Accepts ![1] := by
  decide

-- Same total, different prescribed seed. Also test total-budget rejection with an exact seed.
example : (pigeonholeSearch 2 1).Accepts ![1, 0, 1] ∧ ¬(pigeonholeSearch 2 0).Accepts ![1, 0, 1] ∧
    ¬(pigeonholeSearch 2 1).Accepts ![2, 0, 1] := by decide

-- In the window [2,3] the second part [3] is an indexed seed and the first part has one error.
example : HammingLE 1 (([0, 2, 3].drop 1).take 2) (pattern ![[1], [3]]) := by
  apply (hammingLE_iff_indexed_pigeonholeSearch (k := 1) (j := 1) ![[1], [3]] [0, 2, 3]
    (by decide)).2
  exact ⟨1, (SuffixArrayBWT.mem_occurrences_iff _ _ _).2 (by decide), by decide⟩

-- Deleting [7] shifts the start of seed [8] from pattern offset one to text offset zero.
example : (editDistance (pattern ![[7], [8]]) ([8].extract 0 1)).ret.distance ≤ 1 := by
  apply (editDistance_le_iff_indexed_pigeonholeSearch (k := 1) (a := 0) (b := 1)
    ![[7], [8]] [8] (by decide) (by decide)).2
  refine ⟨![[], [8]], 1, by decide, (SuffixArrayBWT.mem_occurrences_iff _ _ _).2 (by decide), ?_⟩
  apply (pigeonholeSearch_accepts_iff _ _).2
  have hs := (editDistance_eq_zero_iff [8] [8]).2 rfl
  refine ⟨hs, ?_⟩
  rw [Fin.sum_univ_two]
  change (editDistance [7] []).ret.distance + (editDistance [8] [8]).ret.distance ≤ 1
  simpa only [editDistance_nil_right, hs] using (show [7].length + 0 ≤ 1 by decide)

end Cslib.Bioinformatics.Indexing.SearchSchemes
