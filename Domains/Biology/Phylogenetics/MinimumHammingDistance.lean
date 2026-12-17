/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.InformationTheory.Hamming
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Locating a duplication or loss by minimum Hamming distance

`segmentwiseHammingDist` sums character-level Hamming distances over aligned equal-length
segments. `segmentwiseHammingDist_removeNth_min` shows that deleting the duplicated or lost
position `j` minimizes this total: when every surviving segment of `b` is at least as close
to its corresponding segment of `c` as to every differently indexed segment of `c`, the
segmentwise distance after deleting `j` is minimal among all deletion positions. The proof
compares the aligned sums term by term: each summand agrees when the deletion positions
induce the same index, and is otherwise bounded by the nearest-segment hypothesis.

Source: M. Belcaid, A. Bergeron and G. Poisson, "The evolution of the tape measure protein:
units, duplications and losses", BMC Bioinformatics 12(Suppl 9), S10 (2011),
Problem 2 and Proposition 1, https://doi.org/10.1186/1471-2105-12-s9-s10.
-/

@[expose] public section

namespace WantedExt.Biology.MinimumHammingDistanceWanted

open scoped BigOperators

/-- Sum of character-level Hamming distances between aligned equal-length segments. -/
noncomputable def segmentwiseHammingDist {α : Type*} {m L : ℕ}
    (b c : Fin m → Fin L → α) : ℕ := by
  classical
  exact ∑ k, hammingDist (b k) (c k)

open Classical in
/-- Let `b` omit ancestral position `j`, while `c` contains all positions, with all segments
of the same length. If each surviving segment of `b` is at least as close to its corresponding
segment of `c` as to every differently indexed segment of `c`, then deleting position `j`
minimizes the total aligned Hamming distance. Ties are allowed.
The original position of the compacted segment `b k` is `j.succAbove k`.

Source: M. Belcaid, A. Bergeron and G. Poisson, "The evolution of the tape measure protein:
units, duplications and losses", BMC Bioinformatics 12(Suppl 9), S10 (2011),
Problem 2 and Proposition 1, https://doi.org/10.1186/1471-2105-12-s9-s10. -/
public theorem segmentwiseHammingDist_removeNth_min
    {α : Type*} {m L : ℕ} (b : Fin m → Fin L → α)
    (c : Fin (m + 1) → Fin L → α) (j : Fin (m + 1))
    (hnearest : ∀ (k : Fin m) (ℓ : Fin (m + 1)),
      ℓ ≠ j.succAbove k →
        hammingDist (b k) (c (j.succAbove k)) ≤ hammingDist (b k) (c ℓ)) :
    ∀ i : Fin (m + 1),
      segmentwiseHammingDist b (j.removeNth c) ≤
        segmentwiseHammingDist b (i.removeNth c) := by
  intro i
  simp only [segmentwiseHammingDist, Fin.removeNth_apply]
  apply Finset.sum_le_sum
  intro k _
  by_cases h : i.succAbove k = j.succAbove k
  · simp [h]
  · exact hnearest k _ h

end WantedExt.Biology.MinimumHammingDistanceWanted
