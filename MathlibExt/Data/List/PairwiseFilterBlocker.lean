/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Data.List.Pairwise

/-!
# Witnesses for rejection by greedy pairwise filtering

`List.pwFilter` processes a priority list from the right. The element that prevents insertion
survives the entire scan, even when incompatibility is not transitive.
-/

@[expose] public section

namespace List

/-- For a decidable compatibility relation `R`, let `l` be pairwise ordered by any relation `P`.
If `x ∈ l` is absent from `l.pwFilter R`, some retained `y` satisfies both `P x y` and `¬ R x y`.
Neither symmetry of `R` nor transitivity of either relation is required.

Sources: Derived here from the right-to-left recursion for `List.pwFilter` in Batteries. -/
theorem exists_blocker_of_not_mem_pwFilter {α : Type*} {R P : α → α → Prop} [DecidableRel R]
    {l : List α} (hl : l.Pairwise P) {x : α} (hx : x ∈ l) (hout : x ∉ l.pwFilter R) :
    ∃ y ∈ l.pwFilter R, P x y ∧ ¬ R x y := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    obtain ⟨ha, ht⟩ := pairwise_cons.mp hl
    by_cases h : ∀ b ∈ l.pwFilter R, R a b
    · rw [pwFilter_cons_of_pos h] at hout ⊢
      obtain ⟨hxa, hxl⟩ := not_or.mp (mt mem_cons.mpr hout)
      obtain ⟨y, hy, hp⟩ := ih ht ((mem_cons.mp hx).resolve_left hxa) hxl
      exact ⟨y, mem_cons_of_mem _ hy, hp⟩
    · rw [pwFilter_cons_of_neg h] at hout ⊢
      rcases mem_cons.mp hx with rfl | hx
      · classical
        simp only [not_forall, Classical.not_imp] at h
        obtain ⟨y, hy, hxy⟩ := h
        exact ⟨y, hy, ha y (pwFilter_subset l hy), hxy⟩
      · exact ih ht hx hout

end List
