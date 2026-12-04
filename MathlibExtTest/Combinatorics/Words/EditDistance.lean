/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Words.EditDistance

/-!
# Tests for the edit distance between finite words

Concrete words over `ℕ`, checked against the definitions: one insertion, deletion and
substitution starting from `[0, 1]`; the swap `[0, 1] ↦ [1, 0]`, which is no single edit, takes
a chain of exactly two edits and has edit distance `2`; the distances `ed([0], []) = 1` and
`ed([0, 1], [0, 2]) = 1`; and windows of `[0, 1, 2, 3, 4]`, including one that runs past the
end of the word.
-/

@[expose] public section

namespace MathlibExtTest.Combinatorics.Words.EditDistance

open MetaMathlibExt.EditDistance

/-! ### One-step edits -/

/-- Insertion of `2` between `0` and `1`. -/
example : OneEdit [0, 1] [0, 2, 1] := ⟨[0], [1], 2, 2, Or.inl ⟨rfl, rfl⟩⟩

/-- Deletion of the first letter. -/
example : OneEdit [0, 1] [1] := ⟨[], [1], 0, 0, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩

/-- Substitution of `2` for the last letter. -/
example : OneEdit [0, 1] [0, 2] := ⟨[0], [], 1, 2, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩

/-- Substitution of a letter by itself is allowed. -/
example : OneEdit [0] [0] := ⟨[], [], 0, 0, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩

/-- **A swap of two letters is not one edit.** The word `[0, 1]` cannot be turned into
`[1, 0]` by one insertion, deletion or substitution of a letter.

Source: S. Ganguly, E. Mossel and M. Z. Rácz, "Sequence assembly from corrupted shotgun reads",
arXiv:1601.07086 (2016), Section 2 (the operations defining the edit distance `ed`). -/
theorem not_oneEdit_swap : ¬ OneEdit ([0, 1] : List ℕ) [1, 0] := by
  rintro ⟨u, v, a, b, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩
  · have e₁ := congrArg List.length h₁
    have e₂ := congrArg List.length h₂
    simp only [List.length_append, List.length_cons, List.length_nil] at e₁ e₂
    omega
  · have e₁ := congrArg List.length h₁
    have e₂ := congrArg List.length h₂
    simp only [List.length_append, List.length_cons, List.length_nil] at e₁ e₂
    omega
  · rcases u with _ | ⟨c, _ | ⟨d, u⟩⟩
    · simp only [List.nil_append, List.cons.injEq] at h₁ h₂
      rw [← h₁.2] at h₂
      simp at h₂
    · simp only [List.cons_append, List.nil_append, List.cons.injEq] at h₁ h₂
      obtain ⟨h₁c, -⟩ := h₁
      obtain ⟨h₂c, -⟩ := h₂
      omega
    · simp at h₁

/-- Deleting a letter cannot lengthen a word. -/
example : ¬ OneEdit ([0] : List ℕ) [0, 1, 2] := by
  rintro ⟨u, v, a, b, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩ <;>
  · have e₁ := congrArg List.length h₁
    have e₂ := congrArg List.length h₂
    simp only [List.length_append, List.length_cons, List.length_nil] at e₁ e₂
    omega

/-! ### Chains of edits -/

example : EditsIn 0 ([0, 1] : List ℕ) [0, 1] := (rfl : ([0, 1] : List ℕ) = [0, 1])

example : ¬ EditsIn 0 ([0, 1] : List ℕ) [1, 0] := by
  change ¬ ([0, 1] : List ℕ) = [1, 0]
  decide

/-- A no-op substitution is a chain of one edit from a word to itself. -/
example : EditsIn 1 ([0] : List ℕ) [0] :=
  ⟨[0], ⟨[], [], 0, 0, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩, rfl⟩

/-- Delete the first letter, then append it: two edits from `[0, 1]` to `[1, 0]`. -/
example : EditsIn 2 ([0, 1] : List ℕ) [1, 0] :=
  ⟨[1], ⟨[], [1], 0, 0, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩,
    ⟨[1, 0], ⟨[1], [], 0, 0, Or.inl ⟨rfl, rfl⟩⟩, rfl⟩⟩

example : ¬ EditsIn 1 ([0, 1] : List ℕ) [1, 0] := by
  rintro ⟨z, hz, h⟩
  have h' : z = [1, 0] := h
  subst h'
  exact not_oneEdit_swap hz

example : ¬ EditsIn 1 ([] : List ℕ) [] := by
  rintro ⟨z, ⟨u, v, a, b, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩, h⟩
  · have h' : z = [] := h
    subst h'
    simp at h₂
  · simp at h₁
  · simp at h₁

/-! ### Edit distances -/

/-- **The swap of two letters is at edit distance two.** The words `[0, 1]` and `[1, 0]` are
at edit distance `2`: two edits suffice, and neither zero edits nor one edit does.

Source: S. Ganguly, E. Mossel and M. Z. Rácz, "Sequence assembly from corrupted shotgun reads",
arXiv:1601.07086 (2016), Section 2 (the edit distance `ed`). -/
theorem editDist_swap : editDist ([0, 1] : List ℕ) [1, 0] = 2 := by
  have h₂ : EditsIn 2 ([0, 1] : List ℕ) [1, 0] :=
    ⟨[1], ⟨[], [1], 0, 0, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩,
      ⟨[1, 0], ⟨[1], [], 0, 0, Or.inl ⟨rfl, rfl⟩⟩, rfl⟩⟩
  unfold editDist
  refine le_antisymm (Nat.sInf_le h₂) (le_csInf ⟨2, h₂⟩ fun k hk => ?_)
  rcases k with _ | _ | k
  · have h₀ : ([0, 1] : List ℕ) = [1, 0] := hk
    exact absurd h₀ (by decide)
  · obtain ⟨z, hz, h⟩ := hk
    have h' : z = [1, 0] := h
    subst h'
    exact absurd hz not_oneEdit_swap
  · omega

example : editDist ([0, 1] : List ℕ) [1, 0] ≠ 1 := by
  rw [editDist_swap]
  decide

example : editDist ([0] : List ℕ) [] = 1 := by
  have h₁ : EditsIn 1 ([0] : List ℕ) [] := ⟨[], ⟨[], [], 0, 0, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩, rfl⟩
  unfold editDist
  refine le_antisymm (Nat.sInf_le h₁) (le_csInf ⟨1, h₁⟩ fun k hk => ?_)
  rcases k with _ | k
  · have h₀ : ([0] : List ℕ) = [] := hk
    exact absurd h₀ (by decide)
  · omega

example : editDist ([0, 1] : List ℕ) [0, 2] = 1 := by
  have h₁ : EditsIn 1 ([0, 1] : List ℕ) [0, 2] :=
    ⟨[0, 2], ⟨[0], [], 1, 2, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩, rfl⟩
  unfold editDist
  refine le_antisymm (Nat.sInf_le h₁) (le_csInf ⟨1, h₁⟩ fun k hk => ?_)
  rcases k with _ | k
  · have h₀ : ([0, 1] : List ℕ) = [0, 2] := hk
    exact absurd h₀ (by decide)
  · omega

example : editDist ([0, 1] : List ℕ) [0, 1] = 0 := by
  unfold editDist
  exact Nat.eq_zero_of_le_zero (Nat.sInf_le (rfl : ([0, 1] : List ℕ) = [0, 1]))

/-! ### Windows -/

example : window [0, 1, 2, 3, 4] 1 3 = [1, 2, 3] := rfl

example : window [0, 1, 2, 3, 4] 1 3 ≠ [0, 1, 2] := by decide

example : window [0, 1, 2, 3, 4] 0 2 = [0, 1] := rfl

/-- A window that runs past the end of the word is shorter. -/
example : window [0, 1, 2] 2 3 = [2] := rfl

example : window [0, 1, 2] 2 3 ≠ [2, 0, 0] := by decide

end MathlibExtTest.Combinatorics.Words.EditDistance
