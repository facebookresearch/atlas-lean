/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Preference.Rationalization
import Mathlib.Tactic.FinCases

/-! # Tests for `Domains.Economics.Preference.Rationalization` -/

namespace DomainsTest.Economics.Preference.Rationalization

open MathlibExt.Economics.Preference.Rationalization

/-- Choose `true` whenever it is available. -/
noncomputable def preferTrue (B : Set Bool) : Bool := by
  classical
  exact if true ∈ B then true else false

theorem preferTrue_mem (B : Set Bool) (hB : B.Nonempty) : preferTrue B ∈ B := by
  classical
  unfold preferTrue
  split_ifs with h
  · exact h
  · obtain ⟨z, hz⟩ := hB
    cases z
    · exact hz
    · exact absurd hz h

/-- Choosing `true` whenever it is available has no anomalous choices, so it is consistent with
order rationalization theory. -/
example : ConsistentWithOrder preferTrue := by
  classical
  refine (consistentWithOrder_iff_noBinaryChainCycles preferTrue_mem).2 fun x hx => ?_
  have hrev : ∀ a b, Rev preferTrue a b → False := by
    rintro a b ⟨B, B', ⟨hB, hBB', hne, hmem⟩, -, -⟩
    unfold preferTrue at hne hmem
    by_cases h : true ∈ B'
    · have h1 : true ∈ B := by simpa [h] using hmem
      simp [h, h1] at hne
    · have h1 : true ∉ B := fun h' => h (hBB' h')
      simp [h, h1] at hne
  cases hx with
  | single h => exact hrev _ _ h
  | tail _ h => exact hrev _ _ h

/-- A choice function on four alternatives that picks `1` from `{0, 1, 2}` and `0` from `{0, 1}`
and from all four. -/
noncomputable def flip (B : Set (Fin 4)) : Fin 4 := by
  classical
  exact if B = {0, 1, 2} then 1 else if (0 : Fin 4) ∈ B then 0 else
    if (1 : Fin 4) ∈ B then 1 else if (2 : Fin 4) ∈ B then 2 else 3

theorem flip_mem (B : Set (Fin 4)) (hB : B.Nonempty) : flip B ∈ B := by
  classical
  unfold flip
  split_ifs with h₀ h₁ h₂ h₃
  · rw [h₀]; simp
  · exact h₁
  · exact h₂
  · exact h₃
  · obtain ⟨z, hz⟩ := hB
    fin_cases z
    · exact absurd hz h₁
    · exact absurd hz h₂
    · exact absurd hz h₃
    · exact hz

/-- That choice function violates Weak WARP (`C({0, 1}) = C(A) = 0` but `C({0, 1, 2}) = 1`), so it
is not consistent with basic rationalization theory. -/
example : ¬ ConsistentWithBasic flip := by
  classical
  rw [consistentWithBasic_iff_weakWARP flip_mem]
  intro hW
  have hne : ({0, 1} : Set (Fin 4)) ≠ {0, 1, 2} := by
    intro h
    have : (2 : Fin 4) ∈ ({0, 1} : Set (Fin 4)) := h ▸ (by simp)
    simp at this
  have huniv : (Set.univ : Set (Fin 4)) ≠ {0, 1, 2} := by
    intro h
    have : (3 : Fin 4) ∈ ({0, 1, 2} : Set (Fin 4)) := h ▸ Set.mem_univ _
    simp at this
  refine hW 0 1 {0, 1, 2} Set.univ (by decide) ?_ (Set.subset_univ _) ?_ ?_ ?_
  · intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
    tauto
  · simp [flip, hne]
  · simp [flip, huniv]
  · simp [flip]

end DomainsTest.Economics.Preference.Rationalization
