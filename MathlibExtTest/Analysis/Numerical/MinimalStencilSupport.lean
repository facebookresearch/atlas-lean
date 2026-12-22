/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Numerical.MinimalStencilSupport

open MathlibExt.Numerical

private def shift (u : ℕ → Bool) (j : ℕ) : Bool := u (j + 1)
private def generousReads (j : ℕ) : Finset ℕ := {j, j + 1}

private theorem shift_local (j : ℕ) : DependsOn (fun u => shift u j) (generousReads j : Set ℕ) := by
  intro u v h
  exact h (j + 1) (by simp [generousReads])

-- The advertised read set includes the center, but only the right neighbor is essential.
example (j : ℕ) (r : Set ℕ) : DependsOn (fun u => shift u j) r ↔ j + 1 ∈ r := by
  constructor
  · intro h
    apply (stencil_reads_iff shift generousReads shift_local j r).mp h
    refine ⟨fun _ => false, fun k => k == j + 1, ?_, ?_⟩
    · intro k hk
      simp [hk]
    · simp [shift]
  · intro hj u v h
    exact h (j + 1) hj

private def eventuallyTrue (u : ℕ → Bool) : Prop := ∃ n : ℕ, ∀ m ≥ n, u m = true

private theorem eventuallyTrue_of_agree_except {u v : ℕ → Bool} (i : ℕ)
    (h : ∀ j, j ≠ i → u j = v j) : eventuallyTrue u → eventuallyTrue v := by
  rintro ⟨n, hn⟩
  refine ⟨max n (i + 1), fun m hm => ?_⟩
  have him : i + 1 ≤ m := (le_max_right n (i + 1)).trans hm
  rw [← h m (by omega)]
  exact hn m ((le_max_left n (i + 1)).trans hm)

-- An infinite read can have no individually essential site and still not be constant.
example : essentialSites eventuallyTrue = ∅ ∧ ¬ DependsOn eventuallyTrue ∅ := by
  constructor
  · ext i
    constructor
    · rintro ⟨u, v, h, hne⟩
      exact hne (propext ⟨eventuallyTrue_of_agree_except i h,
        eventuallyTrue_of_agree_except i (fun j hj => (h j hj).symm)⟩)
    · exact False.elim
  · intro h
    have he : eventuallyTrue (fun _ => true) = eventuallyTrue (fun _ => false) :=
      h (fun _ hj => False.elim hj)
    obtain ⟨n, hn⟩ := he ▸ (show eventuallyTrue (fun _ => true) from ⟨0, fun _ _ => rfl⟩)
    exact Bool.noConfusion (hn n le_rfl)
