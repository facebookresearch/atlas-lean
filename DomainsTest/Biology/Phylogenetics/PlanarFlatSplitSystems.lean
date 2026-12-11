/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.PlanarFlatSplitSystems

/-! # Boundary checks for proper split systems and their encodings -/

@[expose] public section

open Phylogenetics.PlanarSplits Set

-- These are the two orientations of just one split; the improper split is absent.
example : {false} ∈ twoLabelSplit.sides ∧ {true} ∈ twoLabelSplit.sides ∧
    (∅ : Set Bool) ∉ twoLabelSplit.sides := by
  refine ⟨⟨false, rfl⟩, ⟨true, rfl⟩, ?_⟩
  intro h
  exact Set.not_nonempty_empty (twoLabelSplit.proper h)

-- Other ground types of the same size have the same obstruction, regardless of their topes.
example (M : AcyclicTopes (Fin 2)) : ¬ M.HasRank 3 :=
  not_hasRank_three_of_card_two (by decide) M

-- On three labels rank three is possible: the full Boolean cube has all partial signs as
-- covectors and singleton supports as its cocircuits.
private def fullTopes : AcyclicTopes (Fin 3) where
  topes := univ
  positive := trivial
  opposite := by intros; trivial
  composition := by intros; right; intros; trivial

private def atLabel (i : Fin 3) (x : Fin 3) : Option Bool := if x = i then some true else none

private theorem atLabel_cocircuit (i : Fin 3) : fullTopes.IsCocircuit (atLabel i) := by
  refine ⟨fun _ _ => trivial, ⟨i, by simp [atLabel]⟩, ?_⟩
  intro w _ hw hs
  obtain ⟨j, hj⟩ := hw
  have hji : j = i := by simpa [atLabel] using hs.1 hj
  apply hs.2
  intro x hx
  have hxi : x = i := by simpa [atLabel] using hx
  simpa [hxi, ← hji] using hj

example : fullTopes.HasRank 3 := by
  refine ⟨Finset.univ, ?_, by decide, ?_⟩
  · intro v hv
    obtain ⟨x, hx⟩ := hv.2.1
    exact ⟨x, Finset.mem_univ _, hx⟩
  · intro C hC
    have hall : ∀ i, i ∈ C := by
      intro i
      obtain ⟨x, hx, hxi⟩ := hC _ (atLabel_cocircuit i)
      have : x = i := by simpa [atLabel] using hxi
      exact this ▸ hx
    rw [Finset.eq_univ_of_forall hall]
    decide
