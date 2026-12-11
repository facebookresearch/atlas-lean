/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.Antonim

open MathlibExt.GameTheory.Antonim MetaMathlibExt MetaMathlibExt.SpragueGrundy

namespace MathlibExtTest.GameTheory.Antonim

-- The largest heap can pass the size 5 to reach 3. Equal positive sizes, a second zero,
-- changing two labels and removing an empty heap are not legal prefix reductions.
example : [5, 0, 3] ∈ lowerPrefixes [5, 0, 9] ∧ [5, 0, 5] ∉ lowerPrefixes [5, 0, 9] ∧
    [5, 0, 0] ∉ lowerPrefixes [5, 0, 9] ∧ [4, 0, 8] ∉ lowerPrefixes [5, 0, 9] ∧
    [5, 9] ∉ lowerPrefixes [5, 0, 9] := by decide

-- Five heaps occupying every size below 5 are immobile, though many chips remain.
private def packed : Board := ⟨([2, 4, 1, 3], 0), by decide⟩
example : moves packed = ∅ := by decide

-- The formal state type excludes an all-zero tuple with more than one heap.
example : ¬ LosingCompletion [0] 0 := fun ⟨h, _⟩ => h.2 (by simp)
example : LosingCompletion [] 0 := by
  have h := losing_completion_mex [] (by decide)
  apply (h.2.2 0).2; symm; rw [h.2.1]
  apply (maximumNimMex_eq_iff _ _).2
  exact ⟨by decide, fun n hn => by omega⟩

-- A finite certificate for the concrete four-heap test. Check each row from its legal
-- followers and the shared mex characterization, without evaluating `Nat.find`.
private def expected : List ℕ → ℕ
  | [0,1,2,3] | [0,2,1,3] | [0,3,1,2] | [0,3,2,1] => 4
  | [0,1,2,4] | [0,2,1,4] => 3
  | [0,1,2,5] | [0,2,1,5] => 6
  | [0,3,1,4] => 2
  | [0,3,1,5] => 7
  | [0,3,2,4] => 1
  | [0,3,2,5] => 8
  | _ => 0

private def rows : Finset (List ℕ) :=
  {[0,1,2,3], [0,2,1,3], [0,3,1,2], [0,3,2,1], [0,1,2,4], [0,2,1,4],
    [0,1,2,5], [0,2,1,5], [0,3,1,4], [0,3,1,5], [0,3,2,4], [0,3,2,5]}

private theorem checked (p : List ℕ) (hp : p ∈ rows) : completion p = expected p := by
  have valid : ∀ q ∈ rows, q.Nodup ∧
      (∀ u ∈ lowerPrefixes q, u ∈ rows ∧ u.sum < q.sum) ∧
      let excluded := q.toFinset ∪ (lowerPrefixes q).image expected
      expected q ∉ excluded ∧ ∀ n ∈ Finset.range (expected q), n ∈ excluded := by decide
  induction p using (measure (fun p : List ℕ => p.sum)).wf.induction with
  | h p ih =>
    obtain ⟨nd, lower, cert⟩ := valid p hp
    have im : (lowerPrefixes p).image completion = (lowerPrefixes p).image expected :=
      Finset.image_congr fun u hu => ih u (lower u hu).2 (lower u hu).1
    rw [(losing_completion_mex p nd).2.1, im, maximumNimMex_eq_iff]
    exact ⟨cert.1, fun n hn => cert.2 n (Finset.mem_range.mpr hn)⟩

-- Both kinds of exclusions matter: the prefix already occupies 0,2,3,5, and legal lower
-- prefixes contribute 1,4,6,7. In particular, picking the first unused size alone fails.
example : (lowerPrefixes [0, 3, 2, 5]).image completion = {1, 4, 6, 7} := by
  have sub : lowerPrefixes [0, 3, 2, 5] ⊆ rows := by decide
  rw [Finset.image_congr (g := expected) (fun u hu => checked u (sub hu))]; decide

example : LosingCompletion [0, 3, 2, 5] 8 ∧ ¬ LosingCompletion [0, 3, 2, 5] 1 := by
  have h := (losing_completion_mex [0, 3, 2, 5] (by decide)).2.2
  have val : completion [0, 3, 2, 5] = 8 := checked _ (by decide)
  rw [h 8, h 1, val]; decide

#print axioms MathlibExt.GameTheory.Antonim.losing_completion_mex

end MathlibExtTest.GameTheory.Antonim
