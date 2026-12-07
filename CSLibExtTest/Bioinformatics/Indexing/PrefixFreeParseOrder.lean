/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

meta import CSLibExt.Bioinformatics.Indexing.PrefixFreeParseOrder
import CSLibExt.Bioinformatics.Indexing.PrefixFreeParseOrder

/-!
# Tests of recursive prefix-free parse order

The oracle constructs and sorts literal rotations of a singly terminated word. It uses neither
parse keys nor the suffix-array bridge. Compare labels as well as output: swapping rows with
identical predecessor letters would otherwise be invisible.
-/

open Cslib.Bioinformatics.Indexing.PrefixFreeParseOrder

namespace CslibTest.PrefixFreeParseOrder

private abbrev Letter := WithBot ℕ
private abbrev Rule := List Letter → Bool
private def every : Rule := fun _ => true
private def terminalOnly : Rule := fun _ => false
private def residue : Rule := fun z => z.foldl (fun h a => 5*h + a.unbotD 0 + 1) 0 % 3 == 0

private def oracle (t : List ℕ) : List ℕ × List Letter :=
  let u := t.map WithBot.some ++ [⊥]
  let labels := (List.range u.length).mergeSort fun i j =>
    decide (u.drop i ++ u.take i ≤ u.drop j ++ u.take j)
  (labels, labels.map fun i => ((u.drop i) ++ (u.take i)).getLastD ⊥)

private def agrees (w v : ℕ) (r s : Rule) (t : List ℕ) : Bool :=
  (rows w v r s t, transform w v r s t) == oracle t

-- Four padding letters, three overlapping trigger starts, two phrases, just one real BWT row.
#guard cuts 2 (trigger 2 terminalOnly) (pad 2) (pad 2) == [0, 1, 2]
#guard parse 2 terminalOnly ([] : List ℕ) == [0, 0]
#guard transform 2 3 terminalOnly every ([] : List ℕ) == [⊥]
#guard rows 2 3 terminalOnly every ([] : List ℕ) == [0]
#guard (context 2 terminalOnly ([] : List ℕ) 0).1.length == 2

-- All starts cut, even at distance one. Rank 0 is an ordinary second-level letter, not its bottom.
private def repeated := [1, 1, 1, 1, 1]
#guard parse 2 every repeated == [0, 1, 4, 4, 4, 3, 2]
#guard starts 2 0 (phrases 2 every repeated) == List.range 8
#guard (context 2 every repeated 0).1 == [WithBot.some 1, WithBot.some 1]
#guard nextStart 2 every repeated 0 == 2
#guard (oracle repeated).1 == [5, 4, 3, 2, 1, 0]
#guard agrees 2 2 every every repeated

-- Hard-hard: the two rows have the same proper suffix at both levels. Only the final
-- rank suffix orders them, and their predecessor letters differ (the first one is bottom).
private def k (j : ℕ) := key 2 2 every every repeated j
#guard (k 0).1 == (k 1).1 && (k 0).2.1 == (k 1).2.1
#guard decide ((k 1).2.2 < (k 0).2.2)

private def words : ℕ → List (List ℕ)
  | 0 => [[]]
  | n + 1 => (words n).flatMap fun t => [1 :: t, 2 :: t]

-- Every binary word of lengths 0 through 4, with two independent widths and trigger policies.
#guard (List.range 5).all fun n => (words n).all fun t => [2, 3].all fun w =>
  [2, 3].all fun v => [every, terminalOnly, residue].all fun r =>
    [every, terminalOnly, residue].all fun s => agrees w v r s t

end CslibTest.PrefixFreeParseOrder
