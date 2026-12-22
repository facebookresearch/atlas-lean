/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Strings.BlockGrouping
meta import CSLibExt.Algorithms.Lean.Strings.BlockGrouping
import Mathlib.Data.List.Permutation

/-! A strict cycle of pairwise block preferences, a globally shortest script, ties and bad moves. -/

namespace Cslib.Algorithms.Lean.BlockGrouping.Tests

-- 0,1,2 denote a,b,c. The word abbccaab prefers a before b (4 vs 5), b before c
-- (2 vs 4), and c before a (2 vs 4). These three cheaper pair choices are inconsistent.
private def word : List ℕ := [0,1,1,2,2,0,0,1]
private def alphabet : List ℕ := [0,1,2]
private def best : List ℕ := [1,2,0]
private def target : List ℕ := [1,1,1,2,2,0,0,0]
private def moves : List ℕ := [0,1,2,3,6,5,4,3,2]

private theorem alphabet_ok : alphabet.Perm word.dedup := by decide
private theorem nine : (bestOrder word).1 = 9 := by
  obtain ⟨perm,price,least⟩ := bestOrder_spec word
  have low : ∀ q ∈ alphabet.permutations', 9 ≤ score word q := by decide
  apply le_antisymm
  · exact (least best (by decide)).trans_eq (by decide)
  · exact (low _ (List.mem_permutations'.mpr (perm.trans alphabet_ok.symm))).trans_eq price.symm

-- A lower bound for *every* indexed script reaching *any* grouped word.
example {s ys : List ℕ} (legal : replay word s = some ys) (grouped : Grouped ys) :
    9 ≤ s.length := by
  obtain ⟨_,_,_,_,_,_,minim⟩ := solve_spec word
  exact nine ▸ minim.2 ⟨s,ys,legal,grouped,rfl⟩

example : replay word moves = some target ∧ moves.length = 9 ∧ score word alphabet = 10 := by
  decide

private def require (ok : Bool) (msg : String) : IO Unit :=
  unless ok do throw (IO.userError msg)

private def check : IO Unit := do
  require (solve word == (9,best,target,moves)) "unique optimal order and exact replayable moves"
  require (replay word moves == some target) "replay on original repeated symbols"
  require ((List.range 4).map (fun k => (layer word alphabet k).length) == [1,3,3,1])
    "one entry for each distinct-symbol subset"
  require (score word best == 9 && score word [1,0,2] == 11) "target choice matters"
  require (solve ([] : List ℕ) == (0,[],[],[])) "empty input"
  require (solve ([4,4,4] : List ℕ) == (0,[4],[4,4,4],[])) "one symbol"
  let tied : List ℕ := [1,0,0,1]
  require (score tied [0,1] == 2 && score tied [1,0] == 2 && (bestOrder tied).1 == 2)
    "two optimal grouped targets"
  require (replay tied (script tied [0,1]) == some [0,0,1,1] &&
    replay tied (script tied [1,0]) == some [1,1,0,0]) "both tied scripts realize their targets"
  require ((solve ([3,3,1,1,2] : List ℕ)).1 == 0) "already grouped in a noncanonical order"
  require (replay word [8] == none && replay ([0] : List ℕ) [0] == none) "invalid swap rejected"
  let missing : List ℕ := [0]
  require (replay [0,1,0] (script [0,1,0] missing) == some [0,0,1] &&
    blocks [0,1,0] missing == [0,0]) "an incomplete order omits occurrences from the target"
  let repeated : List ℕ := [0,0]
  require (score repeated repeated == 1 && script repeated repeated == [] &&
    blocks repeated repeated == [0,0,0,0]) "a repeated block is not a valid symbol order"

#eval check

end Cslib.Algorithms.Lean.BlockGrouping.Tests
