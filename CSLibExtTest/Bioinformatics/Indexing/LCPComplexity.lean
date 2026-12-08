/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Bioinformatics.Indexing.LCPComplexity
meta import CSLibExt.Bioinformatics.Indexing.LCPComplexity

/-!
# Literal substring and multiplicity checks

The oracle grows substrings one letter at a time from each text position. It never sorts
suffixes or consults an LCP. The exhaustive binary corpus includes lengths zero through six;
`k` runs from zero through two past the word length.
-/

namespace Cslib.Bioinformatics.Indexing.LCPComplexity.Tests

open Cslib.Algorithms.Lean.SuffixArray
open Cslib.Bioinformatics.Indexing.LCPComplexity

private def starts : List ℕ → List (List ℕ)
  | [] => []
  | a :: as => [a] :: (starts as).map (a :: ·)

private def slices : List ℕ → List (List ℕ)
  | [] => []
  | a :: as => starts (a :: as) ++ slices as

private def binary : ℕ → List (List ℕ)
  | 0 => [[]]
  | n + 1 => (binary n).flatMap fun w => [0 :: w, 1 :: w]

private def checkWord (s : List ℕ) : Bool := Id.run do
  let raw := slices s
  let unique := raw.eraseDups
  let n := s.length
  let sa := suffixArray s
  let edges := lcpArray s
  unless substringScan n edges == (unique.length, n - 1) do return false
  unless (substrings s 0 n).card == unique.length do return false
  unless distinctRate s == (if n = 0 then none else some (unique.length / (raw.length : ℚ))) do
    return false
  unless unique.all (fun p => occurrenceCount s p == raw.count p) do return false
  for k in List.range (n + 3) do
    let words := raw.filter fun p => p.length == k
    let values := words.eraseDups
    let mass := (words.filter fun p => words.count p > 1).length
    unless (List.range (n + 2)).all (fun r =>
        spectrum s k r == (values.filter fun p => words.count p == r).length) do return false
    let rate (v : ℕ) : Option ℚ := if words.isEmpty then none else some (v / (words.length : ℚ))
    unless (substrings s (k - 1) k).card == values.length && repeatedPositions s k == mass &&
        distinctScan n k sa (0 :: edges) == (values.length, n) &&
        repeatScan k 0 edges == (mass, n - 1) &&
        kmerRate s k == rate values.length && repeatRate s k == rate mass do return false
  return true

#guard (List.range 7).all fun n => (binary n).all checkWord
#guard checkWord [2, 3, 4, 5, 6]
#guard checkWord [2, 0, 1, 0, 1, 0]
#guard occurrenceCount ([] : List ℕ) [] = 1
#guard occurrenceCount [0, 0, 0] [] = 4
#guard occurrenceCount [0, 0, 0] [0, 0] = 2
#guard occurrenceCount [0, 0, 0] [0, 0, 0, 0] = 0
#guard distinctRate [0, 0, 0] = some (1/2)
#guard kmerRate [0, 0, 0] 2 = some (1/2)
#guard repeatRate [0, 0, 0] 2 = some 1
#guard repeatRate [0, 0, 0] 4 = none
#guard kmerRate [0, 0, 0] 0 = none
#guard runLengths 0 0 [0, 2] = []
#guard runLengths 0 3 [0, 2] = [3]
-- The equal first and last LCPs belong to different 1-mers, separated by the zero edge.
#guard lcpArray [0, 0, 1, 1] = [1, 0, 1]
#guard runLengths 1 0 (lcpArray [0, 0, 1, 1]) = [1, 1]
#guard repeatScan 1 0 (lcpArray [0, 0, 1, 1]) = (4, 3)
#guard runLengths 1 0 (lcpArray [0, 0, 0, 0]) = [3]
#guard repeatScan 1 0 [2, 0, 3, 1, 0, 2] = (7, 6)
#guard distinctScan 1 2 [0] [0] = (0, 1)
#guard distinctScan 4 2 [0, 1, 2] [0] = (1, 1)

end Cslib.Bioinformatics.Indexing.LCPComplexity.Tests
