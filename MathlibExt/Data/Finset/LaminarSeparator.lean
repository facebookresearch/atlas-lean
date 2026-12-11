/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Union

/-!
# Separating two sets without crossing a laminar family
-/

@[expose] public section

namespace Finset

/-- Let `F` be a finite family of pairwise nested or disjoint finite sets, and let `A` and `B`
be disjoint. If every member meeting but not containing `A` is disjoint from `B`, some superset
of `A` is disjoint from `B` and is nested with or disjoint from each member of `F`.
Sources: Derived here for the split-compatibility argument in Dong, Fernández-Baca and McMorris,
*Constructing majority-rule supertrees* (2010), Preliminaries, property (CW2). -/
theorem exists_laminar_separator {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {A B : Finset α} (hAB : Disjoint A B)
    (lam : ∀ C ∈ F, ∀ E ∈ F, C ⊆ E ∨ E ⊆ C ∨ Disjoint C E)
    (sep : ∀ C ∈ F, ¬ Disjoint C A → ¬ A ⊆ C → Disjoint C B) :
    ∃ D, A ⊆ D ∧ Disjoint D B ∧ ∀ C ∈ F, C ⊆ D ∨ D ⊆ C ∨ Disjoint C D := by
  classical
  let G := F.filter fun C => ¬ Disjoint C A ∧ ¬ A ⊆ C
  let D := A ∪ G.biUnion id
  have inside {C : Finset α} (hC : C ∈ G) : C ⊆ D := fun _ hx =>
    mem_union_right _ (mem_biUnion.mpr ⟨C, hC, hx⟩)
  refine ⟨D, subset_union_left, disjoint_left.mpr ?_, ?_⟩
  · intro x hx hb
    rcases mem_union.mp hx with ha | hu
    · exact disjoint_left.mp hAB ha hb
    obtain ⟨C, hC, hc⟩ := mem_biUnion.mp hu
    obtain ⟨hf, hm, hn⟩ := mem_filter.mp hC
    exact disjoint_left.mp (sep C hf hm hn) hc hb
  · intro C hC
    by_cases ha : A ⊆ C
    · refine Or.inr (Or.inl (union_subset ha ?_))
      intro x hx
      obtain ⟨E, hE, he⟩ := mem_biUnion.mp hx
      obtain ⟨hf, hm, hn⟩ := mem_filter.mp hE
      rcases lam E hf C hC with h | h | h
      · exact h he
      · exact (hn (ha.trans h)).elim
      · exact (hm (h.mono_right ha)).elim
    by_cases hm : Disjoint C A
    · by_cases hs : ∃ E ∈ G, C ⊆ E
      · obtain ⟨E, he, hc⟩ := hs
        exact Or.inl (hc.trans (inside he))
      refine Or.inr (Or.inr (disjoint_left.mpr ?_))
      intro x hx hd
      rcases mem_union.mp hd with h | h
      · exact disjoint_left.mp hm hx h
      obtain ⟨E, he, hxE⟩ := mem_biUnion.mp h
      obtain ⟨hf, hmeet, _⟩ := mem_filter.mp he
      rcases lam C hC E hf with h | h | h
      · exact hs ⟨E, he, h⟩
      · exact hmeet (hm.mono_left h)
      · exact disjoint_left.mp h hx hxE
    · exact Or.inl (inside (mem_filter.mpr ⟨hC, hm, ha⟩))

end Finset
