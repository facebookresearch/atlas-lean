/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.MinimumHammingDistance

/-!
# Tests for locating a duplication or loss by minimum Hamming distance

Two length-2 segments over `Bool` (`bTest`) surviving from three (`cTest`), with the middle
segment deleted (`j = 1`): each surviving segment matches its ancestral segment exactly, so
the nearest-segment hypothesis holds, deleting position `1` gives total distance `0`, and
deleting position `0` or `2` gives a strictly larger total. The index (dis)agreements
exhibit both branches of the theorem proof's case split: positions inducing the same index,
where the aligned summands agree, and positions inducing different indices, where the
hypothesis applies.

Source: M. Belcaid, A. Bergeron and G. Poisson, "The evolution of the tape measure protein:
units, duplications and losses", BMC Bioinformatics 12(Suppl 9), S10 (2011),
Problem 2 and Proposition 1, https://doi.org/10.1186/1471-2105-12-s9-s10.
-/

namespace DomainsTest.Biology.MinimumHammingDistance

open WantedExt.Biology.MinimumHammingDistanceWanted

/-- Three length-2 segments over `Bool`: all-false, all-true, and mixed. -/
private def cTest : Fin 3 → Fin 2 → Bool := fun j i =>
  if j = 0 then false else if j = 1 then true else decide (i = 1)

/-- Two surviving segments, matching the first and third segments of `cTest`. -/
private def bTest : Fin 2 → Fin 2 → Bool := fun k i =>
  if k = 0 then false else decide (i = 1)

/-- Deleting position `0` reindexes the first surviving segment but not the second. -/
example : (0 : Fin 3).succAbove 0 ≠ (1 : Fin 3).succAbove 0 := by decide

/-- Deleting position `0` keeps the second surviving segment aligned. -/
example : (0 : Fin 3).succAbove 1 = (1 : Fin 3).succAbove 1 := by decide

/-- Deleting position `2` keeps the first surviving segment aligned. -/
example : (2 : Fin 3).succAbove 0 = (1 : Fin 3).succAbove 0 := by decide

/-- Deleting position `2` reindexes the second surviving segment but not the first. -/
example : (2 : Fin 3).succAbove 1 ≠ (1 : Fin 3).succAbove 1 := by decide

/-- The theorem applies on this instance for every deletion position. -/
example (i : Fin 3) :
    segmentwiseHammingDist bTest ((1 : Fin 3).removeNth cTest) ≤
      segmentwiseHammingDist bTest (i.removeNth cTest) := by
  have e0 : bTest 0 = cTest ((1 : Fin 3).succAbove 0) := by decide
  have e1 : bTest 1 = cTest ((1 : Fin 3).succAbove 1) := by decide
  -- Match the classical instances inside `segmentwiseHammingDist` before applying
  -- `hammingDist` lemmas (`decide` facts must come first: they need computable ones).
  refine (letI : DecidableEq Bool := fun a b => Classical.propDecidable (a = b); ?_)
  apply segmentwiseHammingDist_removeNth_min
  rw [Fin.forall_fin_two]
  constructor
  · intro ℓ _
    exact le_trans (le_of_eq (hammingDist_eq_zero.mpr e0)) (Nat.zero_le _)
  · intro ℓ _
    exact le_trans (le_of_eq (hammingDist_eq_zero.mpr e1)) (Nat.zero_le _)

/-- Deleting the middle position gives `0` and is strictly better than the alternatives. -/
example : segmentwiseHammingDist bTest ((1 : Fin 3).removeNth cTest) = 0 ∧
    segmentwiseHammingDist bTest ((1 : Fin 3).removeNth cTest) <
      segmentwiseHammingDist bTest ((0 : Fin 3).removeNth cTest) ∧
    segmentwiseHammingDist bTest ((1 : Fin 3).removeNth cTest) <
      segmentwiseHammingDist bTest ((2 : Fin 3).removeNth cTest) := by
  have e0 : bTest 0 = cTest ((1 : Fin 3).succAbove 0) := by decide
  have e1 : bTest 1 = cTest ((1 : Fin 3).succAbove 1) := by decide
  have hne0 : bTest 0 ≠ cTest ((0 : Fin 3).succAbove 0) := by decide
  have hne1 : bTest 1 ≠ cTest ((2 : Fin 3).succAbove 1) := by decide
  -- Match the classical instances inside `segmentwiseHammingDist` before applying
  -- `hammingDist` lemmas (`decide` facts must come first: they need computable ones).
  refine (letI : DecidableEq Bool := fun a b => Classical.propDecidable (a = b); ?_)
  have hLHS : segmentwiseHammingDist bTest ((1 : Fin 3).removeNth cTest) = 0 := by
    simp only [segmentwiseHammingDist, Fin.removeNth_apply]
    apply Finset.sum_eq_zero
    rw [Fin.forall_fin_two]
    constructor
    · intro _
      exact hammingDist_eq_zero.mpr e0
    · intro _
      exact hammingDist_eq_zero.mpr e1
  refine ⟨hLHS, ?_, ?_⟩
  · rw [hLHS]
    simp only [segmentwiseHammingDist, Fin.removeNth_apply]
    refine lt_of_lt_of_le ?_
      (Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_univ (0 : Fin 2)))
    exact hammingDist_pos.mpr hne0
  · rw [hLHS]
    simp only [segmentwiseHammingDist, Fin.removeNth_apply]
    refine lt_of_lt_of_le ?_
      (Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_univ (1 : Fin 2)))
    exact hammingDist_pos.mpr hne1

end DomainsTest.Biology.MinimumHammingDistance
