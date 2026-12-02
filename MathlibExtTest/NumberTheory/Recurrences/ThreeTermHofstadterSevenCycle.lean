/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.ThreeTermHofstadterSevenCycle

open MetaMathlibExt

-- With the smallest parameters the middle block is empty. Read index 9 from the
-- seed, then compute the next two terms from the public recurrence.
example :
    let init : List ℤ := [1, 2, 3, 4, 5, 6, 7, 6, 12, 12, 5]
    threeTermHofstadterTerm true init 9 = some 12 ∧
      threeTermHofstadterNext true init.toArray = some 7 ∧
      threeTermHofstadterNext true (init.toArray.push 7) = some 13 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [threeTermHofstadterTerm_of_le_length _ _ (by decide),
      threeTermHofstadterLookup_of_pos _ _ (by decide)]
    decide
  · rw [threeTermHofstadterNext_eq _ _ (b₁ := 5) (b₂ := 12) (b₃ := 12)] <;>
      simp (disch := decide) only [threeTermHofstadterLookup_of_pos,
        threeTermHofstadterLookup_true_of_nonpos] <;> decide
  · rw [threeTermHofstadterNext_eq _ _ (b₁ := 7) (b₂ := 5) (b₃ := 12)] <;>
      simp (disch := decide) only [threeTermHofstadterLookup_of_pos] <;> decide

-- At the inclusive endpoint of the second full cycle, the middle seed is still arbitrary.
example (x : ℤ) :
    threeTermHofstadterTerm true
      ((List.range 17).map (fun i : ℕ => (i : ℤ) + 1) ++ [6] ++ [x] ++ [32, 34, 15]) 36 =
      some 15 := by
  exact threeTermHofstadter_sevenCycle (K := 17) (c := 2) (γ := 2) (lam := 0) (mu := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    [x] rfl 1 6 (by decide) (by decide) (by decide)

-- For N = 72, the first three cycle entries at indices 139–141 are 207, 146, and 70
-- (Fox, Table 2). At index 142, the recurrence uses indices 72, -4, and -65.
-- Only those four positive-index entries matter; zeros fill the unread middle block.
example :
    let xs : Array ℤ :=
      (((List.range 72).map fun i : ℕ => (i : ℤ) + 1) ++ List.replicate 66 0 ++
        [207, 146, 70]).toArray
    threeTermHofstadterNext true xs = some 72 := by
  dsimp only
  let front : List ℤ := ((List.range 72).map fun i : ℕ => (i : ℤ) + 1) ++ List.replicate 66 0
  let xs := (front ++ [207, 146, 70]).toArray
  change threeTermHofstadterNext true xs = some 72
  have hf : front.length = 138 := by simp [front]
  have hs : xs.size = 141 := by simp [xs, hf]
  have lookup (j : ℤ) (hj : 0 < j) : threeTermHofstadterLookup true xs j =
      (front ++ [207, 146, 70])[(j - 1).toNat]? := by
    rw [threeTermHofstadterLookup_of_pos _ _ hj]
    exact List.getElem?_toArray
  rw [threeTermHofstadterNext_eq _ _ (b₁ := 70) (b₂ := 146) (b₃ := 207)]
  · have h72 : threeTermHofstadterLookup true xs 72 = some 72 := by
      rw [lookup _ (by decide)]
      change (front ++ [207, 146, 70])[71]? = some 72
      rw [List.getElem?_append_left (by rw [hf]; decide)]
      unfold front
      rw [List.getElem?_append_left (by simp)]
      simp
    have hz₁ := threeTermHofstadterLookup_true_of_nonpos xs (j := -4) (by decide)
    have hz₂ := threeTermHofstadterLookup_true_of_nonpos xs (j := -65) (by decide)
    rw [hs]
    change (threeTermHofstadterLookup true xs 72).bind (fun v₁ =>
      (threeTermHofstadterLookup true xs (-4)).bind (fun v₂ =>
        (threeTermHofstadterLookup true xs (-65)).map (fun v₃ => v₁ + v₂ + v₃))) = some 72
    rw [h72, hz₁, hz₂]
    rfl
  all_goals
    rw [hs, lookup _ (by decide)]
    rw [List.getElem?_append_right (by rw [hf]; decide), hf]
    decide

-- In this residue class N = 72 has the inclusive endpoint 2N - 2 = 142.
example : threeTermHofstadterTerm true ((List.range 72).map fun i : ℕ => (i : ℤ) + 1) 142 =
    some 72 :=
  threeTermHofstadter_padded_linear_period_seven (N := 72) (by decide) 10 0
    (by decide) (by decide) (by decide) (by decide)

-- For N = 74 the inclusive endpoint is instead 2N + 2 = 150, the last entry of a cycle.
example : threeTermHofstadterTerm true ((List.range 74).map fun i : ℕ => (i : ℤ) + 1) 150 =
    some 72 :=
  threeTermHofstadter_padded_linear_period_seven (N := 74) (by decide) 10 6
    (by decide) (by decide) (by decide) (by decide)
