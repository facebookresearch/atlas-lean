/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.SystemsBiology.ExactAICNetworkPruning
import Mathlib.Tactic.NormNum

open CytokineNetwork NestedModel

-- There are no positive sizes to search when the edge universe is empty.
example : selectAll (fun _ : Finset Bool => 7) ∅ [] = ∅ := by simp [selectAll]

-- On a one-edge universe, the positive-size search must return the full model.
example : selectNonempty (fun _ : Finset Bool => 0) {false} [] = {false} := by
  obtain ⟨hz, _⟩ := selectNonempty_spec (D := fun _ : Finset Bool => (0 : ℝ))
    (fun _ _ _ => le_rfl) (O := {false}) (by decide) [] (by simp) (by simp)
  exact Finset.eq_of_subset_of_card_le hz.2 (by simpa using hz.1.card_pos)

-- A strictly better nonempty model is retained even after comparing against the null model.
example : selectAll (fun S : Finset Bool => if true ∈ S then 0 else 5) {true} [] = {true} := by
  let D := fun S : Finset Bool => if true ∈ S then (0 : ℝ) else 5
  have hD : Antitone D := by
    intro S T hST
    by_cases h : true ∈ S
    · simp [D, h, hST h]
    · by_cases ht : true ∈ T <;> norm_num [D, h, ht]
  obtain ⟨hs, hbest⟩ := selectAll_spec hD {true} [] (by simp) (by simp)
  change selectAll D {true} [] = {true}
  by_contra hn
  have hempty : selectAll D {true} [] = ∅ := by
    rcases Finset.subset_singleton_iff.mp hs with h | h
    · exact h
    · exact (hn h).elim
  have h := hbest {true} (by decide)
  rw [hempty] at h
  norm_num [aic, D] at h
