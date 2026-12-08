/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Bioinformatics.Indexing.BWT
public import WantedExt.ComputerScience.BWTRunsWanted

/-! # Run-length FM-index -/

public section

set_option autoImplicit false

namespace Cslib.Bioinformatics.Indexing.BWT

/-- `runEncode L` lists the maximal consecutive blocks of equal letters in `L`, in order,
recording each block as its letter paired with its length. -/
def runEncode {α : Type*} [LinearOrder α] (L : List (WithBot α)) : List (WithBot α × ℕ) :=
  match L with
  | [] => []
  | a :: L =>
    match runEncode L with
    | [] => [(a, 1)]
    | (b, n) :: R => if a = b then (b, n + 1) :: R else (a, 1) :: (b, n) :: R

/-- Start positions of the runs of a run-length encoding `E = [(c₁, n₁), …, (c_k, n_k)]`,
counted from the offset `s`: `runStartPositionsAux E s = [s, s + n₁, …, s + n₁ + ⋯ + n_{k-1}]`,
the prefix sums of the run lengths shifted by `s`. -/
def runStartPositionsAux {α : Type*} (E : List (WithBot α × ℕ)) (s : ℕ) : List ℕ :=
  match E with
  | [] => []
  | (_, n) :: E => s :: runStartPositionsAux E (s + n)

/-- `runStartPositions E` lists one start for each pair in `E`: the sum of the lengths of all
earlier pairs, starting from offset zero. -/
def runStartPositions {α : Type*} (E : List (WithBot α × ℕ)) : List ℕ :=
  runStartPositionsAux E 0

/-- Predecessor search over the run-start directory: the greatest element of
`runStartPositions E` strictly below `r`, or `0` if there is none. When `E = runEncode L` and
`0 < r ≤ L.length`, this is the start of the run containing zero-based position `r - 1`. -/
def predRunStartOf {α : Type*} (E : List (WithBot α × ℕ)) (r : ℕ) : ℕ :=
  ((runStartPositions E).filter (· < r)).max?.getD 0

/-- Occurrences of `c` in the first `k` runs of a run-length encoding: the rank structure
over run heads. -/
def headRank {α : Type*} [LinearOrder α]
    (E : List (WithBot α × ℕ)) (c : WithBot α) (k : ℕ) : ℕ :=
  (((E.take k).filter (fun p => decide (p.1 = c))).map (·.2)).sum

/-- Run-length rank on an encoding `E`: with `k` one less than the number of run starts strictly
below `r` (`0` if there is none), `runRank E c r` is `headRank E c k` plus
`r - predRunStartOf E r` when `(E.getD k (⊥, 0)).1 = c`, and plus `0` otherwise. At `r = 0` it
is zero. When `E = runEncode L` and `0 < r ≤ L.length`, pair `k` is the run containing
zero-based position `r - 1`. -/
def runRank {α : Type*} [LinearOrder α]
    (E : List (WithBot α × ℕ)) (c : WithBot α) (r : ℕ) : ℕ :=
  let k := ((runStartPositions E).filter (· < r)).length - 1
  headRank E c k + (if (E.getD k (⊥, 0)).1 = c then r - predRunStartOf E r else 0)

/-- `C[c]` from the stored encoding: the total length of runs whose head letter is
smaller than `c`. -/
def countLessOf {α : Type*} [LinearOrder α] (E : List (WithBot α × ℕ)) (c : WithBot α) : ℕ :=
  ((E.filter (fun p => decide (p.1 < c))).map (·.2)).sum

/-- Total length of the encoded list: the sum of the stored run lengths. -/
def totalLength {α : Type*} (E : List (WithBot α × ℕ)) : ℕ :=
  (E.map (·.2)).sum

/-- FM-index backward search over a run-length encoding `E`. For the empty pattern, return
`(0, totalLength E)`. For `c :: P`, let `(sp, ep)` be the result for `P` and let
`b = countLessOf E c`. Return `(b + runRank E c sp, b + runRank E c ep)`. -/
def runBackwardSearch {α : Type*} [LinearOrder α] (E : List (WithBot α × ℕ)) : List α → ℕ × ℕ
  | [] => (0, totalLength E)
  | c :: P =>
      let r := runBackwardSearch E P
      let base := countLessOf E c
      (base + runRank E c r.1, base + runRank E c r.2)

/-- **Correctness of the run-length FM-index.** For a finite text `t` over a linearly ordered
alphabet, let `r = runCount t` be the number of runs of `bwt t` (sentinel included). The transform
is stored as its run letters and run lengths (`runEncode`), with rank structures over the run
heads (`runStartPositions`, `headRank`): the encoding and the run-start directory each hold
one entry per run (`r` entries each). A rank query `rank_c(BWT, j)` is answered from the
stored encoding alone (`runRank` over `runEncode (bwt t)`). At prefix length `j = 0` the rank
is zero. For `0 < j ≤ (bwt t).length`, the predecessor selects the run containing zero-based
position `j - 1`. Its contribution is `j` minus its start if its head is the queried letter,
and zero otherwise. Backward search over the encoding (`runBackwardSearch`, with the `C` table
`countLessOf` also derived from the encoding) returns the same interval as
`backwardSearch`. Indexing is zero-based with half-open intervals
`[sp, ep)`; `rank L c r` counts `c` in the first `r` letters, the one-based `BWT[1..j]`.
Rank queries are in bounds (`r ≤ |bwt|`).

Sources: V. Mäkinen and G. Navarro, *Succinct Suffix Arrays Based on Run-Length Encoding*,
Nordic Journal of Computing 12(1) (2005); T. Gagie, G. Navarro and N. Prezza,
*Fully Functional Suffix Trees and Optimal Text Searching in BWT-Runs Bounded Space*,
Journal of the ACM 67(1) (2020), SODA (2018), arXiv:1809.02792. -/
theorem_wanted runLengthFMIndex_spec {α : Type*} [LinearOrder α] (t : List α) :
  (runEncode (bwt t)).length = runCount t ∧
    (runStartPositions (runEncode (bwt t))).length = runCount t ∧
    (∀ (c : WithBot α) (r : ℕ), r ≤ (bwt t).length →
      runRank (runEncode (bwt t)) c r = rank (bwt t) c r) ∧
    ∀ P : List α, runBackwardSearch (runEncode (bwt t)) P = backwardSearch (bwt t) P

end Cslib.Bioinformatics.Indexing.BWT
