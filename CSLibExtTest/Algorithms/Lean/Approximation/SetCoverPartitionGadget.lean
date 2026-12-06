/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Approximation.SetCoverPartitionGadget
import Mathlib.Data.Fintype.Pi

namespace Cslib.Algorithms.Approximation

private def cubeSide (b : Fin 2) : Set (Fin 2 → Bool) := {u | u b = true}

-- The witness setting just the negative-side labels to true avoids the entire signed union.
example : SeparatesUpTo cubeSide 2 := by
  apply (separatesUpTo_iff_no_cover _ _).2
  intro P Q hd _ hcover
  let u : Fin 2 → Bool := fun b => decide (b ∈ Q)
  have hu : u ∈ (⋃ b ∈ P, cubeSide b) ∪ (⋃ b ∈ Q, (cubeSide b)ᶜ) := hcover.symm ▸ Set.mem_univ u
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_compl_iff, cubeSide, Set.mem_ofPred_eq,
    u, decide_eq_true_eq] at hu
  rcases hu with ⟨b, hbP, hbQ⟩ | ⟨b, hbQ, hnbQ⟩
  · exact (Finset.disjoint_left.mp hd hbP hbQ).elim
  · exact hnbQ hbQ

-- Different labels may name identical sides; choosing opposite sides then covers the universe.
example : ¬ SeparatesUpTo (fun _ : Fin 2 => ({true} : Set Bool)) 2 := by
  intro h
  have hno := (separatesUpTo_iff_no_cover _ _).1 h {0} {1} (by decide) (by decide)
  apply hno
  apply Set.eq_univ_of_forall
  intro b
  cases b <;> simp

-- Even with no labels, the empty request passes with a point and fails on an empty universe.
example : SeparatesUpTo (fun _ : Fin 0 => (∅ : Set Unit)) 1 := by
  apply (separatesUpTo_iff_no_cover _ _).2
  intro P Q _ _ hcover
  have hu : () ∈ (⋃ _ ∈ P, (∅ : Set Unit)) ∪ (⋃ _ ∈ Q, (∅ : Set Unit)ᶜ) :=
    hcover.symm ▸ Set.mem_univ ()
  simp at hu

example : ¬ SeparatesUpTo (fun _ : Fin 0 => (∅ : Set (Fin 0))) 1 := by
  intro h
  have hno := (separatesUpTo_iff_no_cover _ _).1 h ∅ ∅ (by simp) (by simp)
  exact hno (Subsingleton.elim _ _)

end Cslib.Algorithms.Approximation
