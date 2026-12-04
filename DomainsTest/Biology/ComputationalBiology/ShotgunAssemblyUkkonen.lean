/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.ShotgunAssemblyUkkonen
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Tests for Ukkonen's condition in its bridging form

Every definition is exercised directly on concrete sequences, with positive and negative
instances: a read at a position, a bridged copy and three unbridged ones, an interleaved pair of
maximal repeats together with sequences that fail maximality or whose copies overlap, a triple
repeat together with sequences whose three outer letters agree or whose copies overlap, the
likelihood of reads that do and do not occur, and the unbridged probability with and without a
positive bridging window. The theorems are then applied to those sequences, which also shows
that their hypotheses are satisfiable.
-/

@[expose] public section

namespace DomainsTest.Biology.ComputationalBiology.ShotgunAssemblyUkkonen

open Domains.Biology.ComputationalBiology.ShotgunAssemblyUkkonen
open MetaMathlibExt (windows)

/-- `[0] ++ [1,1] ++ [3] ++ [2,2] ++ [4] ++ [1,1] ++ [5] ++ [2,2] ++ [6]`: the factors `[1,1]`
at the positions 1 and 7 and `[2,2]` at the positions 4 and 10 form an interleaved pair of
maximal repeats. -/
def interleavedSeq : List ℕ := [0, 1, 1, 3, 2, 2, 4, 1, 1, 5, 2, 2, 6]

/-- The sequence obtained from `interleavedSeq` by exchanging the gaps `[3]` and `[5]`. -/
def interleavedSwap : List ℕ := [0, 1, 1, 5, 2, 2, 4, 1, 1, 3, 2, 2, 6]

/-- `[0] ++ [1,1] ++ [2] ++ [1,1] ++ [3] ++ [1,1] ++ [4]`: the factor `[1,1]` at the positions
1, 4 and 7 is a triple repeat. -/
def tripleSeq : List ℕ := [0, 1, 1, 2, 1, 1, 3, 1, 1, 4]

/-! ### `readAt` -/

-- The read of length three starting at position one of `[0,1,2,3,4]`.
example : readAt 3 1 [0, 1, 2, 3, 4] = [1, 2, 3] := by decide

example : readAt 3 1 [0, 1, 2, 3, 4] ≠ [0, 1, 2] := by decide

-- Fewer than `L` letters remain at the end of the sequence.
example : readAt 3 3 [0, 1, 2, 3, 4] = [3, 4] := by decide

/-! ### `IsBridged` -/

-- A read of length five starting at position two covers the copy of length two at position
-- four together with one letter on each side.
example : IsBridged 5 [2] 4 2 := by decide

-- A read of length five starting at position zero stops before the copy ends, and a read
-- starting at the copy has no letter to its left: neither bridges it.
example : ¬ IsBridged 5 [0] 4 2 := by decide

example : ¬ IsBridged 5 [4] 4 2 := by decide

-- A read of length three starting at position three covers the copy and the letter on its
-- left, but ends at the copy's last letter, so it has no letter on the right.
example : ¬ IsBridged 3 [3] 4 2 := by decide

-- One bridging read among those listed is enough.
example : IsBridged 5 [0, 4, 2] 4 2 := by decide

/-! ### `IsInterleavedRepeatPair` -/

example : IsInterleavedRepeatPair interleavedSeq [1, 1] [2, 2] 1 4 7 10 := by decide

-- With the same letter after both copies of `[1,1]` the pair is no longer maximal.
example : ¬ IsInterleavedRepeatPair [0, 1, 1, 3, 2, 2, 4, 1, 1, 3, 2, 2, 6] [1, 1] [2, 2]
    1 4 7 10 := by decide

-- The copies must come in the order `t₁ < t₂ < t₃ < t₄`, with `[2,2]` first here there is no
-- second copy of `[1,1]` beyond position 10.
example : ¬ IsInterleavedRepeatPair interleavedSeq [2, 2] [1, 1] 4 7 10 13 := by decide

-- The four copies must be pairwise disjoint. Here the copy of `[1,2]` at position 1 and the
-- copy of `[2,3]` at position 2 overlap.
example : ¬ IsInterleavedRepeatPair [0, 1, 2, 3, 5, 4, 1, 2, 2, 3] [1, 2] [2, 3] 1 2 6 8 := by
  decide

-- Here the second copy of `[1,2]` and the first copy of `[1]` start at the same position.
example : ¬ IsInterleavedRepeatPair [0, 1, 2, 3, 1, 2, 4, 1, 5] [1, 2] [1] 1 4 4 7 := by decide

-- Here the second copy of `[1,2]` runs into the second copy of `[2,3]`.
example : ¬ IsInterleavedRepeatPair [0, 1, 2, 4, 2, 3, 1, 2, 3] [1, 2] [2, 3] 1 4 6 7 := by
  decide

/-! ### `IsTripleRepeat` -/

example : IsTripleRepeat tripleSeq [1, 1] 1 4 7 := by decide

-- The same letter after all three copies makes the triple repeat non-maximal on the right.
example : ¬ IsTripleRepeat [0, 1, 1, 2, 1, 1, 2, 1, 1, 2] [1, 1] 1 4 7 := by decide

-- The same letter before all three copies makes it non-maximal on the left.
example : ¬ IsTripleRepeat [9, 1, 1, 0, 9, 1, 1, 2, 9, 1, 1, 3] [1, 1] 1 5 9 := by decide

-- The three copies must be pairwise disjoint: inside a run of five letters `1` the copies at
-- positions 1 and 2, or at positions 3 and 4, overlap.
example : ¬ IsTripleRepeat [0, 1, 1, 1, 1, 1, 2] [1, 1] 1 2 4 := by decide

example : ¬ IsTripleRepeat [0, 1, 1, 1, 1, 1, 2] [1, 1] 1 3 4 := by decide

/-! ### `kmers_eq_windows` -/

example : Cslib.Bioinformatics.Assembly.DeBruijn.kmers 2 [0, 1, 2] = [[0, 1], [1, 2]] := by
  rw [kmers_eq_windows]
  decide

example : Cslib.Bioinformatics.Assembly.DeBruijn.kmers 2 interleavedSeq =
    windows 2 interleavedSeq :=
  kmers_eq_windows 2 interleavedSeq

/-! ### `exists_confusable_of_interleaved` and `exists_confusable_of_tripleRepeat` -/

example : ∃ s' : List ℕ, s' ≠ interleavedSeq ∧ s'.length = interleavedSeq.length ∧
    (windows 3 s').Perm (windows 3 interleavedSeq) :=
  exists_confusable_of_interleaved (A := [1, 1]) (B := [2, 2]) (t₁ := 1) (t₂ := 4) (t₃ := 7)
    (t₄ := 10) (by decide) (by decide) (by decide) (by decide)

-- The exchanged sequence is the one the proof produces: it really differs from the original
-- and really has the same windows, which are not in the same order.
example : interleavedSwap ≠ interleavedSeq := by decide

example : (windows 3 interleavedSwap).Perm (windows 3 interleavedSeq) := by decide

example : windows 3 interleavedSwap ≠ windows 3 interleavedSeq := by decide

example : ∃ s' : List ℕ, s' ≠ tripleSeq ∧ s'.length = tripleSeq.length ∧
    (windows 3 s').Perm (windows 3 tripleSeq) :=
  exists_confusable_of_tripleRepeat (A := [1, 1]) (t₁ := 1) (t₂ := 4) (t₃ := 7) (by decide)
    (by decide) (by decide) (by decide)

/-! ### `readLikelihood` -/

-- `[0,1,0,1]` has the three windows `[0,1]`, `[1,0]`, `[0,1]` of length two, so a single read
-- `[0,1]` has likelihood `2/3` and a single read `[1,1]` has likelihood `0`.
example : readLikelihood 2 [0, 1, 0, 1] [[0, 1]] = 2 / 3 := by
  have hc : (windows 2 ([0, 1, 0, 1] : List ℕ)).count [0, 1] = 2 := by decide
  simp only [readLikelihood, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, hc]
  norm_num

example : readLikelihood 2 [0, 1, 0, 1] [[1, 1]] = 0 := by
  have hc : (windows 2 ([0, 1, 0, 1] : List ℕ)).count [1, 1] = 0 := by decide
  simp only [readLikelihood, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, hc]
  norm_num

-- Two reads multiply, and the empty data set has likelihood one.
example : readLikelihood 2 [0, 1, 0, 1] [[0, 1], [1, 0]] = 2 / 9 := by
  have hc : (windows 2 ([0, 1, 0, 1] : List ℕ)).count [0, 1] = 2 := by decide
  have hc' : (windows 2 ([0, 1, 0, 1] : List ℕ)).count [1, 0] = 1 := by decide
  simp only [readLikelihood, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, hc, hc']
  norm_num

example : readLikelihood 2 [0, 1, 0, 1] [] = 1 := by
  simp [readLikelihood]

/-! ### `readLikelihood_eq_of_windows_perm` and `exists_readLikelihood_eq_of_interleaved` -/

example (R : List (List ℕ)) :
    readLikelihood 3 interleavedSwap R = readLikelihood 3 interleavedSeq R :=
  readLikelihood_eq_of_windows_perm (by decide) (by decide) R

example : ∃ s' : List ℕ, s' ≠ interleavedSeq ∧ s'.length = interleavedSeq.length ∧
    ∀ R : List (List ℕ), readLikelihood 3 s' R = readLikelihood 3 interleavedSeq R :=
  exists_readLikelihood_eq_of_interleaved (A := [1, 1]) (B := [2, 2]) (t₁ := 1) (t₂ := 4)
    (t₃ := 7) (t₄ := 10) (by decide) (by decide) (by decide) (by decide)

/-! ### `unbridgedProb` and `reads_ge_of_error_prob_le` -/

-- With `N/G = 2` and a bridging window `L - ℓ - 1 = 1`, a copy stays unbridged with
-- probability `e⁻²`.
example : unbridgedProb 2 1 3 1 = Real.exp (-2) := by
  rw [unbridgedProb, show max ((3 : ℝ) - 1 - 1) 0 = 1 by norm_num]
  norm_num

example : unbridgedProb 2 1 3 1 < 1 := by
  rw [unbridgedProb, show max ((3 : ℝ) - 1 - 1) 0 = 1 by norm_num, Real.exp_lt_one_iff]
  norm_num

-- A repeat at least as long as the reads leaves no bridging window, and the copy is then
-- unbridged with probability one whatever the number of reads.
example : unbridgedProb 2 1 3 5 = 1 := by
  rw [unbridgedProb, show max ((3 : ℝ) - 5 - 1) 0 = 0 by norm_num]
  norm_num

-- The lower bound is attained: with `G = 2`, `L - ℓ - 1 = 1` and `ε = e⁻¹/2`, one read makes
-- the error probability exactly `ε`, and the bound reads `1 ≤ 1`.
example : (2 : ℝ) / (2 * (3 - 1 - 1)) * Real.log (1 / (2 * (Real.exp (-1) / 2))) ≤ 1 := by
  refine reads_ge_of_error_prob_le (N := 1) (G := 2) (L := 3) (ℓ := 1) (by norm_num)
    (by norm_num) (by positivity) ?_
  rw [unbridgedProb, show max ((3 : ℝ) - 1 - 1) 0 = 1 by norm_num, pow_two, ← Real.exp_add]
  norm_num

example : (2 : ℝ) / (2 * (3 - 1 - 1)) * Real.log (1 / (2 * (Real.exp (-1) / 2))) = 1 := by
  rw [show (1 : ℝ) / (2 * (Real.exp (-1) / 2)) = Real.exp 1 by
    rw [Real.exp_neg]
    field_simp]
  rw [Real.log_exp]
  norm_num

end DomainsTest.Biology.ComputationalBiology.ShotgunAssemblyUkkonen

end
