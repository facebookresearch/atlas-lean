/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Sort

/-! # Choosing a fixed number of least-scoring elements of a finite set -/

@[expose] public section

namespace Finset

/-- For a finite set `s` with decidable equality and scores in a linear order, take the
first `k` members in a list ordered by nondecreasing score. Ties use the arbitrary enumeration
of `s`; when fewer than `k` members exist, take all of them.
Sources: Fixed-size nearest-neighbor selection in O'Connell et al., Online Methods and
Supplementary Algorithm 1, https://doi.org/10.1038/ng.3583; general ordered-score form here. -/
noncomputable def lowestScores {α β : Type*} [DecidableEq α] [LinearOrder β]
    (s : Finset α) (f : α → β) (k : ℕ) : Finset α :=
  ((s.toList.mergeSort fun i j => decide (f i ≤ f j)).take k).toFinset

/-- Given a finite set with decidable equality, linearly ordered scores and a natural quota,
the selected set is a subset of the input, has cardinality the minimum of quota and input
size, and each selected element scores at most every omitted input element.
Sources: Derived here for the fixed-size selection in O'Connell et al., Online Methods and
Supplementary Algorithm 1, https://doi.org/10.1038/ng.3583. -/
theorem lowestScores_spec {α β : Type*} [DecidableEq α] [LinearOrder β] (s : Finset α)
    (f : α → β) (k : ℕ) :
    s.lowestScores f k ⊆ s ∧ (s.lowestScores f k).card = min k s.card ∧
      ∀ i ∈ s.lowestScores f k, ∀ j ∈ s, j ∉ s.lowestScores f k → f i ≤ f j := by
  let l := s.toList.mergeSort fun i j => decide (f i ≤ f j)
  have hm {i} : i ∈ l ↔ i ∈ s := by simp [l]
  have hn : l.Nodup := (List.mergeSort_perm _ _).nodup_iff.mpr s.nodup_toList
  have hs : l.Pairwise (fun i j => f i ≤ f j) := by
    simpa only [l, decide_eq_true_eq] using List.pairwise_mergeSort
      (le := fun i j => decide (f i ≤ f j))
      (by simpa using fun i j h => @le_trans β _ (f i) (f j) (f h))
      (by simpa using fun i j => le_total (f i) (f j)) s.toList
  change (l.take k).toFinset ⊆ s ∧ _ ∧ _
  refine ⟨fun _ hi => hm.mp (List.mem_of_mem_take (List.mem_toFinset.mp hi)), ?_, ?_⟩
  · change (l.take k).toFinset.card = _
    rw [List.toFinset_card_of_nodup (hn.take), List.length_take]
    simp [l]
  · intro i hi j hj hj'
    have hjl := hm.mpr hj
    rw [← List.take_append_drop k l, List.mem_append] at hjl
    have hd := hjl.resolve_left (fun h => hj' (List.mem_toFinset.mpr h))
    rw [← List.take_append_drop k l, List.pairwise_append] at hs
    exact hs.2.2 i (List.mem_toFinset.mp hi) j hd

end Finset
