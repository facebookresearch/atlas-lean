/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ComputerScience.BWTRuns
public meta import CSLibExt.ComputerScience.BWTRuns

/-!
# Tests for the number of Burrows–Wheeler runs

The text `[2, 1, 3, 1, 3, 1]` has transform `[1, 3, 3, 2, ⊥, 1, 1]` and five runs.
Executed fixtures cover first-row, equal-letter, changed-letter, sentinel and invalid-row
cases. Corollaries derive the count from the run-start pattern and bound it by the seven
sentinel-inclusive rows.

## References

* M. Burrows and D. J. Wheeler, *A Block-Sorting Lossless Data Compression Algorithm*,
  Digital SRC Research Report 124 (1994).
* T. Gagie, G. Navarro and N. Prezza,
  *Fully Functional Suffix Trees and Optimal Text Searching in BWT-Runs Bounded Space*,
  Journal of the ACM 67(1) (2020), SODA (2018), arXiv:1809.02792.
-/

namespace CSLibExtTest.ComputerScience.BWTRuns

open Cslib.Bioinformatics.Indexing.BWT

private def text : List ℕ := [2, 1, 3, 1, 3, 1]

#guard bwt text = [↑(1 : ℕ), ↑(3 : ℕ), ↑(3 : ℕ), ↑(2 : ℕ), ⊥, ↑(1 : ℕ), ↑(1 : ℕ)]
#guard (List.range 8).map (isRunStart text) =
  [true, true, false, true, true, true, false, false]
#guard runCount text = 5

example (h : (List.range 8).map (isRunStart text) =
    [true, true, false, true, true, true, false, false]) :
    runCount text = 5 ∧ isRunStart text 7 = false := by
  have hrows := congrArg (List.take 7) h
  change (List.range 7).map (isRunStart text) =
    [true, true, false, true, true, true, false] at hrows
  have hcount := congrArg (List.countP id) hrows
  rw [List.countP_map] at hcount
  change (List.range 7).countP (isRunStart text) = 5 at hcount
  have hout := congrArg (fun l : List Bool => l.getD 7 true) h
  change isRunStart text 7 = false at hout
  constructor
  · rw [runCount_eq_countP, length_bwt]
    exact hcount
  · exact hout

example : runCount text ≤ 7 := by
  rw [runCount_eq_countP]
  calc
    (List.range (bwt text).length).countP (isRunStart text) ≤
        (List.range (bwt text).length).length := List.countP_le_length
    _ = 7 := by rw [List.length_range, length_bwt]; rfl

end CSLibExtTest.ComputerScience.BWTRuns
