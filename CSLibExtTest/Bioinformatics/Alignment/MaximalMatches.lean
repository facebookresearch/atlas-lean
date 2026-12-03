/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Alignment.MaximalMatches
public meta import CSLibExt.Bioinformatics.Alignment.MaximalMatches

/-!
# Maximal exact and maximal unique match tests

Executed fixtures for `IsMaximalMatch`, found by a brute-force scan of all triples: MEMs that are
not unique in the reference; MUMs that are not unique in the query; matches at either end of a
string; the length bound `L`; the `n + m - 1` maximal matches of two unary strings; the `k * l`
MEMs of `(ba)^k` and `(ca)^l`. On pseudo-random texts the scan is checked against the counting
bound for MUMs, against the suffix-array enumeration of `isMaximalMatch_nil_iff_suffixArray`, and
against the suffix-array widths of `isMaximalMatch_iff_saSearch`. Each run throws on a
disagreement.
-/

namespace Cslib.Bioinformatics.Alignment.MaximalMatches

open Cslib.Algorithms.Lean.SuffixArray Cslib.Algorithms.Lean.StringMatching
  Cslib.Bioinformatics.Indexing.SuffixArraySearch

/-- All triples `(i, j, len)` with `i < n`, `j < m` and `len ≤ min n m`, which contain every
maximal match of strings of lengths `n` and `m`. -/
def candidates (n m : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range n).flatMap fun i => (List.range m).flatMap fun j =>
    (List.range (min n m + 1)).map fun len => (i, j, len)

/-- The maximal matches of `R` and `Q`, found by testing every candidate triple. -/
def bruteMatches {α : Type} [DecidableEq α] (U : List (List α)) (R Q : List α) (L : ℕ) :
    List (ℕ × ℕ × ℕ) :=
  (candidates R.length Q.length).filter fun t => decide (IsMaximalMatch U R Q L t.1 t.2.1 t.2.2)

/-- The reference of the first fixture, `xabyabz`. -/
def R₁ : List Char := "xabyabz".toList
/-- The query of the first fixture, `abzabw`. -/
def Q₁ : List Char := "abzabw".toList

-- `ab` occurs twice in `R₁`, so only `abz` gives a MUM; it is also unique in `Q₁`.
#guard bruteMatches [] R₁ Q₁ 1 = [(1, 0, 2), (1, 3, 2), (4, 0, 3), (4, 3, 2)]
#guard bruteMatches [R₁] R₁ Q₁ 1 = [(4, 0, 3)]
#guard bruteMatches [R₁, Q₁] R₁ Q₁ 1 = [(4, 0, 3)]
-- `b` against `b` extends to the left, and `(4, 0, 2)` extends to the right.
#guard !decide (IsMaximalMatch [] R₁ Q₁ 1 2 1 1)
#guard !decide (IsMaximalMatch [] R₁ Q₁ 1 4 0 2)
-- The length bound: only `abz` has length at least three.
#guard bruteMatches [] R₁ Q₁ 3 = [(4, 0, 3)]
-- An empty match is never a match.
#guard !decide (IsMaximalMatch [] R₁ Q₁ 0 0 0 0)

/-- The reference of the second fixture, `abzy`. -/
def R₂ : List Char := "abzy".toList
/-- The query of the second fixture, `abzqabz`, in which `abz` occurs twice. -/
def Q₂ : List Char := "abzqabz".toList

-- `abz` is unique in `R₂` but not in `Q₂`: two MUMs, at distinct query positions, and no match
-- unique in both strings. The second one ends at the end of `Q₂`.
#guard bruteMatches [] R₂ Q₂ 2 = [(0, 0, 3), (0, 4, 3)]
#guard bruteMatches [R₂] R₂ Q₂ 2 = [(0, 0, 3), (0, 4, 3)]
#guard bruteMatches [R₂, Q₂] R₂ Q₂ 2 = []

-- Two unary strings have `n + m - 1` maximal matches, one per diagonal, and no MUM.
#guard bruteMatches [] "aaaa".toList "aaa".toList 1 =
  [(0, 0, 3), (0, 1, 2), (0, 2, 1), (1, 0, 3), (2, 0, 2), (3, 0, 1)]
#guard bruteMatches ["aaaa".toList] "aaaa".toList "aaa".toList 1 = []

-- `(ba)^k` and `(ca)^l` have exactly `k * l` MEMs, all of length one between two `a`s.
#guard (List.range 5).all fun k => (List.range 5).all fun l =>
  let R := (List.replicate k ['b', 'a']).flatten
  let Q := (List.replicate l ['c', 'a']).flatten
  let mems := bruteMatches [] R Q 1
  mems.length == k * l && mems.all fun t => t.1 % 2 == 1 && t.2.1 % 2 == 1 && t.2.2 == 1

/-- A pseudo-random text of length `n` over `{0, 1, 2}`. -/
def randText (seed n : ℕ) : List ℕ :=
  (List.range n).map fun i => (seed * 7 + i * i * 13 + i * seed) % 3

/-- The fixtures `(R, Q)` of the randomized checks. -/
def randPairs : List (List ℕ × List ℕ) :=
  (List.range 12).map fun k => (randText k (k % 5 + 4), randText (k + 5) (k % 4 + 3))

-- When `U` contains `R`, distinct maximal matches start at distinct query positions, so there
-- are at most `|Q|` of them.
#guard randPairs.all fun (R, Q) => [1, 2].all fun L => [[R], [R, Q]].all fun U =>
  let mums := bruteMatches U R Q L
  (mums.map fun t => t.2.1).Nodup && mums.length ≤ Q.length

/-- The MEMs found from the suffix array of `R` as in `isMaximalMatch_nil_iff_suffixArray`: for
each query position `j`, the rows of the suffix-array interval of `Q[j, j + L)`, each with its
longest-common-prefix length, keeping the left-maximal ones. -/
def saMatches (R Q : List ℕ) (L : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range Q.length).flatMap fun j =>
    if j + L ≤ Q.length then
      let iv := saSearch R ((Q.drop j).take L)
      (List.range (iv.2 - iv.1)).filterMap fun d =>
        let i := (suffixArray R).getD (iv.1 + d) 0
        if i = 0 ∨ j = 0 ∨ R[i - 1]? ≠ Q[j - 1]? then
          some (i, j, lcp (suffix R i) (suffix Q j))
        else none
    else []

#guard randPairs.all fun (R, Q) => [1, 2, 3].all fun L =>
  (saMatches R Q L).isPerm (bruteMatches [] R Q L)

-- A MEM is unique in a text exactly when the suffix-array interval of its string there has
-- width one.
#guard randPairs.all fun (R, Q) => (bruteMatches [] R Q 1).all fun t =>
  let w := (R.drop t.1).take t.2.2
  [R, Q].all fun T =>
    decide ((occurrences w T).length = 1) == decide ((saSearch T w).2 - (saSearch T w).1 = 1)

end Cslib.Bioinformatics.Alignment.MaximalMatches
