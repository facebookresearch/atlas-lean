/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Finpartition.MultiMerge

/-!
# Tests for merging a set of blocks of a finite set partition

Merging two of the three singletons of `Fin 3`: the result, its single new part and its number
of parts, and the merged set recovered from the union. Merging a single part changes nothing,
which is why the correspondence with mergers needs at least two parts.
-/

@[expose] public section

open Finset Finpartition

/-- The blocks `{0}` and `{1}` of the partition of `Fin 3` into singletons. -/
abbrev twoSingletons : Finset (Finset (Fin 3)) := {{0}, {1}}

theorem twoSingletons_subset :
    twoSingletons ⊆ (⊥ : Finpartition (univ : Finset (Fin 3))).parts := by
  decide

theorem twoSingletons_nonempty : twoSingletons.Nonempty := ⟨{0}, by simp⟩

/-- Merging `{0}` and `{1}` among the singletons of `Fin 3` gives `{{0, 1}, {2}}`. -/
example : (mergeParts ⊥ twoSingletons twoSingletons_subset twoSingletons_nonempty).parts =
    {{0, 1}, {2}} := by
  decide

/-- Merging two of the three singletons of `Fin 3` leaves two parts. -/
example : #(mergeParts ⊥ twoSingletons twoSingletons_subset twoSingletons_nonempty).parts = 2 := by
  have h := card_mergeParts twoSingletons_subset twoSingletons_nonempty (by decide)
  rw [Finpartition.card_bot, card_univ, Fintype.card_fin] at h
  simpa using h

/-- The merger coarsens the partition into singletons. -/
example : (⊥ : Finpartition (univ : Finset (Fin 3))) ≤
    mergeParts ⊥ twoSingletons twoSingletons_subset twoSingletons_nonempty :=
  le_mergeParts _ _

/-- Its only new part is `{0, 1}`. -/
example : (mergeParts ⊥ twoSingletons twoSingletons_subset twoSingletons_nonempty).parts \
    (⊥ : Finpartition (univ : Finset (Fin 3))).parts = {{0, 1}} := by
  rw [mergeParts_sdiff _ _ (by decide)]
  decide

/-- `{0, 1}` is not a part of the partition into singletons. -/
example : twoSingletons.sup id ∉ (⊥ : Finpartition (univ : Finset (Fin 3))).parts :=
  sup_notMem_parts twoSingletons_subset (by decide)

/-- The singleton `{2}` is not inside the union `{0, 1}` of the merged parts. -/
example : ¬ ({2} : Finset (Fin 3)) ⊆ twoSingletons.sup id := by
  rw [subset_sup_iff_mem twoSingletons_subset (by decide)]
  decide

/-- Merging a single part gives back the partition. -/
example {α : Type*} [DecidableEq α] {s : Finset α} (P : Finpartition s) {A : Finset α}
    (hA : A ∈ P.parts) : mergeParts P {A} (singleton_subset_iff.2 hA) (singleton_nonempty A) = P :=
  Finpartition.ext (by
    change insert (({A} : Finset (Finset α)).sup id) (P.parts \ {A}) = P.parts
    rw [sup_singleton, id, sdiff_singleton_eq_erase, insert_erase hA])
