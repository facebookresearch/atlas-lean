/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Order.Iterate
import Mathlib.Order.CompleteLattice.Lemmas
import Mathlib.Order.Directed

/-!
# Kleene iteration from a post-fixed point

Let `f` be a monotone self-map of a complete lattice that preserves suprema of nonempty directed
sets. For every post-fixed point `x ≤ f x`, the supremum `⨆ n, f^[n] x` of the iterates is a fixed
point of `f`. Mathlib's `fixedPoints.lfp_eq_sSup_iterate` is the case `x = ⊥`.

## Main results

* `Function.map_iSup_iterate_eq_of_le_map`
-/

@[expose] public section

namespace Function

/-- If `f` is monotone and preserves directed suprema and `x ≤ f x`, then
`f (⨆ n, f^[n] x) = ⨆ n, f^[n] x`. -/
theorem map_iSup_iterate_eq_of_le_map {α : Type*} [CompleteLattice α] {f : α → α}
    (hf_mono : Monotone f)
    (hf_cont : ∀ (s : Set α), s.Nonempty → DirectedOn (· ≤ ·) s → f (sSup s) = sSup (f '' s))
    {x : α} (hx : x ≤ f x) :
    f (⨆ n : ℕ, f^[n] x) = ⨆ n : ℕ, f^[n] x := by
  have hseq_mono : Monotone (fun n : ℕ => f^[n] x) :=
    hf_mono.monotone_iterate_of_le_map hx
  have hdir : DirectedOn (· ≤ ·) (Set.range (fun n : ℕ => f^[n] x)) :=
    hseq_mono.directed_le.directedOn_range
  rw [iSup, hf_cont _ (Set.range_nonempty _) hdir]
  have himg : f '' (Set.range (fun n : ℕ => f^[n] x)) = Set.range (fun n : ℕ => f^[n + 1] x) := by
    ext y
    simp only [Set.mem_image, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
      exact ⟨n, (Function.iterate_succ_apply' f n x)⟩
    · rintro ⟨n, rfl⟩
      exact ⟨f^[n] x, ⟨n, rfl⟩, (Function.iterate_succ_apply' f n x).symm⟩
  rw [himg]
  conv_rhs => rw [← iSup]
  rw [← sup_iSup_nat_succ (fun n => f^[n] x)]
  apply le_antisymm (le_sup_right) (sup_le _ le_rfl)
  exact le_iSup_of_le 0 hx

end Function
