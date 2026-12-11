/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Indexing.BWT
import Mathlib.Data.List.Destutter

/-!
# Number of runs in the Burrows–Wheeler transform

`runCount` counts maximal equal-letter runs in the sentinel-inclusive transform, and
`isRunStart` tests valid zero-based rows. `runCount_eq_countP` equates these counts by counting
adjacent letter changes after the first row.

## References

* M. Burrows and D. J. Wheeler, *A Block-Sorting Lossless Data Compression Algorithm*,
  Digital SRC Research Report 124 (1994).
* T. Gagie, G. Navarro and N. Prezza,
  *Fully Functional Suffix Trees and Optimal Text Searching in BWT-Runs Bounded Space*,
  Journal of the ACM 67(1) (2020), SODA (2018), arXiv:1809.02792.
-/

public section

set_option autoImplicit false

namespace Cslib.Bioinformatics.Indexing.BWT

private theorem destutter_length_cons {α : Type*} [DecidableEq α]
    (l : List α) (a d : α) :
    (List.destutter (· ≠ ·) (a :: l)).length =
      (List.range l.length).countP
        (fun j => decide (l.getD j d ≠ (a :: l).getD j d)) + 1 := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih =>
    rw [List.destutter_cons_cons, ← List.destutter_cons', ← List.destutter_cons']
    rw [List.length_cons, List.range_succ_eq_map, List.countP_cons, List.countP_map]
    by_cases h : a = b
    · subst b
      simp [ih, Function.comp_def]
    · simp [h, Ne.symm h, ih, Function.comp_def, Nat.add_assoc]

/-- The number of maximal runs of equal letters in the sentinel-inclusive transform. -/
def runCount {α : Type*} [LinearOrder α] (t : List α) : ℕ :=
  (List.destutter (· ≠ ·) (bwt t)).length

/-- A valid zero-based row starts a run when it is first or its last-column letter differs from
the preceding row's letter. -/
def isRunStart {α : Type*} [LinearOrder α] (t : List α) (j : ℕ) : Bool :=
  decide (j < (bwt t).length ∧
    (j = 0 ∨ (bwt t).getD j ⊥ ≠ (bwt t).getD (j - 1) ⊥))

/-- **Number of BWT runs.** For a finite text `t` over a linearly ordered alphabet,
`bwt t` appends a unique smallest sentinel. Its number `r(t)` of maximal equal-letter runs
is the number of run-start rows. In zero-based indexing a valid row `j` starts a run exactly
when `j = 0` or its letter differs from the preceding letter; this is the one-based condition
`j = 1` or `BWT[j] ≠ BWT[j - 1]`. Runs are linear and include the sentinel.

Sources: M. Burrows and D. J. Wheeler, *A Block-Sorting Lossless Data Compression Algorithm*,
Digital SRC Research Report 124 (1994); T. Gagie, G. Navarro and N. Prezza,
*Fully Functional Suffix Trees and Optimal Text Searching in BWT-Runs Bounded Space*,
Journal of the ACM 67(1) (2020), SODA (2018), arXiv:1809.02792. -/
public theorem runCount_eq_countP {α : Type*} [LinearOrder α] (t : List α) :
  runCount t = (List.range (bwt t).length).countP (isRunStart t)
    := by
  unfold runCount isRunStart
  generalize bwt t = l
  cases l with
  | nil => simp
  | cons a l =>
    rw [destutter_length_cons l a ⊥, List.length_cons, List.range_succ_eq_map,
      List.countP_cons, List.countP_map]
    simp only [Nat.zero_lt_succ, true_or, and_self, decide_true]
    congr 1
    apply List.countP_congr
    intro j hj
    have h : j < l.length := List.mem_range.mp hj
    simp [h]

end Cslib.Bioinformatics.Indexing.BWT
