/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Words.RelativePositionReflection

/-! # Tests for reflection of binary words -/

namespace MetaMathlibExt

private def abba (i : ℕ) : Bool := decide (i % 4 = 0 ∨ i % 4 = 3)

private def baab (i : ℕ) : Bool := decide (i % 4 = 1 ∨ i % 4 = 2)

private theorem abba_infinite : BothLettersInfinite abba := by
  refine bothLettersInfinite_iff.mpr fun a => Set.infinite_of_forall_exists_gt fun n => ?_
  cases a
  · exact ⟨4 * (n + 1) + 1, by simp [abba, Nat.add_mod], by omega⟩
  · exact ⟨4 * (n + 1), by simp [abba], by omega⟩

private theorem baab_infinite : BothLettersInfinite baab := by
  refine bothLettersInfinite_iff.mpr fun a => Set.infinite_of_forall_exists_gt fun n => ?_
  cases a
  · exact ⟨4 * (n + 1), by simp [baab], by omega⟩
  · exact ⟨4 * (n + 1) + 1, by simp [baab, Nat.add_mod], by omega⟩

private theorem abba_dimers (i : ℕ) : abba (2 * i) ≠ abba (2 * i + 1) := by
  simp only [abba, ne_eq, decide_eq_decide]
  omega

private theorem baab_dimers (i : ℕ) : baab (2 * i) ≠ baab (2 * i + 1) := by
  simp only [baab, ne_eq, decide_eq_decide]
  omega

private theorem complement_abba : (fun i => !abba i) = baab := by
  funext i
  by_cases h : i % 4 = 0 ∨ i % 4 = 3
  · have h' : ¬ (i % 4 = 1 ∨ i % 4 = 2) := by omega
    simp [abba, baab, h, h']
  · have h' : i % 4 = 1 ∨ i % 4 = 2 := by omega
    simp [abba, baab, h, h']

private theorem complement_baab : (fun i => !baab i) = abba := by
  funext i
  rw [← congrFun complement_abba i, Bool.not_not]

-- The two explicit words witness membership in both images and in their target classes.
example :
    baab ∈ (fun w : ℕ → Bool => fun i => !w i) '' {w | BothLettersInfinite w ∧ w 0 = true} ∧
    baab ∈ {w | BothLettersInfinite w ∧ w 0 = false} ∧
    abba ∈ (fun w : ℕ → Bool => fun i => !w i) '' {w | BothLettersInfinite w ∧ w 0 = false} ∧
    abba ∈ {w | BothLettersInfinite w ∧ w 0 = true} :=
  ⟨⟨abba, ⟨abba_infinite, rfl⟩, complement_abba⟩, ⟨baab_infinite, rfl⟩,
    ⟨baab, ⟨baab_infinite, rfl⟩, complement_baab⟩, ⟨abba_infinite, rfl⟩⟩

-- The first two pairs are `ab`, `ba` and `ba`, `ab`, respectively.
example : relativePosition abba 1 = 1 ∧ relativePosition abba 2 = -1 ∧
    relativePosition baab 1 = -1 ∧ relativePosition baab 2 = 1 := by
  rw [relativePosition_of_dimers abba_dimers 1 (by decide),
    relativePosition_of_dimers abba_dimers 2 (by decide),
    relativePosition_of_dimers baab_dimers 1 (by decide),
    relativePosition_of_dimers baab_dimers 2 (by decide)]
  decide

-- Compute the signed relation from the two independent dimer computations.
private theorem opposite_positions (n : ℕ) (hn : 1 ≤ n) :
    relativePosition abba n = -relativePosition baab n := by
  rw [relativePosition_of_dimers abba_dimers n hn, relativePosition_of_dimers baab_dimers n hn,
    ← congrFun complement_abba (2 * (n - 1))]
  cases abba (2 * (n - 1)) <;> decide

-- Exercise both image equalities through the public API.
example : baab ∈ {w | BothLettersInfinite w ∧ w 0 = false} ∧
    abba ∈ {w | BothLettersInfinite w ∧ w 0 = true} := by
  constructor
  · rw [← reflection_image_and_relativePosition.1]
    exact ⟨abba, ⟨abba_infinite, rfl⟩, complement_abba⟩
  · rw [← reflection_image_and_relativePosition.2.1]
    exact ⟨baab, ⟨baab_infinite, rfl⟩, complement_baab⟩

-- The sign criterion recovers the entire reflected word, not only its initial bit.
example : (fun i => !abba i) = baab :=
  (reflection_image_and_relativePosition.2.2 abba baab abba_infinite baab_infinite).mpr
    opposite_positions

end MetaMathlibExt
