/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.RobinsonFouldsCatalogueBound

/-!
# Swapping the leaf copies selected by a triple cover

An exact cover identifies one right occurrence of each element. Swap that
occurrence with the left copy and leave every other occurrence fixed. The
position labels and the unique anchor and marker labels do not change.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted.UnitMarker

-- Exchange each left occurrence with its selected right occurrence and fix the rest.
def swapSlot {n m : ℕ} (triple : Fin m → Fin 3 → Fin n)
    (pick : Fin n → Fin m × Fin 3) : Slot n m → Slot n m
  | .inl s => .inr (pick s)
  | .inr p =>
    if pick (triple p.1 p.2) = p then .inl (triple p.1 p.2) else .inr p

/-- **The selected occurrence swap is involutive.**
The selected slot exchange is its own inverse when selections contain their element.

Source: derived here. -/
theorem swapSlot_involutive {n m : ℕ} (triple : Fin m → Fin 3 → Fin n)
    (pick : Fin n → Fin m × Fin 3) (hp : ∀ s, triple (pick s).1 (pick s).2 = s) :
    Function.Involutive (swapSlot triple pick) := by
  intro x
  cases x with
  | inl s => simp [swapSlot, hp s]
  | inr p =>
    by_cases h : pick (triple p.1 p.2) = p <;> simp [swapSlot, h]

/-- **Swap the left and selected right occurrences.** The selected slot for each element
is required to contain that element, so this is a bijection even before budget counting.
The exact bijection is derived here, adapting the cover exchange from the source.

Source: [R. Chaudhary, J. G. Burleigh and D. Fernández-Baca,
*Inferring species trees from incongruent multi-copy gene trees using the Robinson-Foulds
distance* (Additional file 1, §1, pp. 1–3)][chaudhary2013multree]. -/
def occurrenceSwap {n m : ℕ} (triple : Fin m → Fin 3 → Fin n)
    (pick : Fin n → Fin m × Fin 3) (hp : ∀ s, triple (pick s).1 (pick s).2 = s) :
    Slot n m ≃ Slot n m :=
  (swapSlot_involutive triple pick hp).toPerm _

private theorem element_swapSlot {n m : ℕ} (triple : Fin m → Fin 3 → Fin n)
    (pick : Fin n → Fin m × Fin 3) (hp : ∀ s, triple (pick s).1 (pick s).2 = s)
    (s : Slot n m) : element triple (swapSlot triple pick s) = element triple s := by
  cases s with
  | inl s => exact hp s
  | inr p =>
    by_cases h : pick (triple p.1 p.2) = p <;> simp [swapSlot, h, element]

/-- **The leaf bijection from the cover.** It preserves every position index and fixes
all marker leaves and the anchor.

Source: derived here. -/
def coverLeafSwap {n m : ℕ} (triple : Fin m → Fin 3 → Fin n)
    (pick : Fin n → Fin m × Fin 3) (hp : ∀ s, triple (pick s).1 (pick s).2 = s) :
    LeafId n m ≃ LeafId n m :=
  Equiv.sumCongr (Equiv.refl Unit) (Equiv.sumCongr (Equiv.refl (Fin m))
    (Equiv.prodCongr (occurrenceSwap triple pick hp) (Equiv.refl (Fin 4))))

/-- **The cover bijection preserves every label.** The element within a moved copy is unchanged.

Source: derived here. -/
theorem coverLeafSwap_preserves_tags {n m : ℕ} (triple : Fin m → Fin 3 → Fin n)
    (pick : Fin n → Fin m × Fin 3) (hp : ∀ s, triple (pick s).1 (pick s).2 = s)
    (x : LeafId n m) : leafTag triple (coverLeafSwap triple pick hp x) = leafTag triple x := by
  rcases x with u | j | ⟨s, k⟩
  · rfl
  · rfl
  · change Sum.inr (Sum.inr (element triple (swapSlot triple pick s), k)) =
      Sum.inr (Sum.inr (element triple s, k))
    rw [element_swapSlot triple pick hp]

/-- **The cover bijection maps each complete occurrence side to another occurrence side.**

Source: derived here. -/
theorem occurrence_map_coverSwap {n m : ℕ} (triple : Fin m → Fin 3 → Fin n)
    (pick : Fin n → Fin m × Fin 3) (hp : ∀ s, triple (pick s).1 (pick s).2 = s)
    (s : Slot n m) :
    (occurrence s).map (coverLeafSwap triple pick hp).toEmbedding =
      occurrence (occurrenceSwap triple pick hp s) := by
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy, h⟩ := Finset.mem_map.mp hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_image.mpr ⟨k, hk, h⟩
  · intro hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    refine Finset.mem_map.mpr ⟨position s k, Finset.mem_image.mpr ⟨k, hk, rfl⟩, ?_⟩
    rfl

/-- **The cover bijection preserves unselected branch sides.** If no occurrence from a triple
is selected, all 13 leaves of that branch are fixed pointwise.

Source: derived here. -/
theorem branch_map_coverSwap_of_unselected {n m : ℕ} (triple : Fin m → Fin 3 → Fin n)
    (pick : Fin n → Fin m × Fin 3) (hp : ∀ s, triple (pick s).1 (pick s).2 = s)
    (j : Fin m) (h : ∀ s, (pick s).1 ≠ j) :
    (branch j).map (coverLeafSwap triple pick hp).toEmbedding = branch j := by
  have hf (y : LeafId n m) (hy : y ∈ branch j) : coverLeafSwap triple pick hp y = y := by
    rw [branch, Finset.mem_insert] at hy
    rcases hy with rfl | hy
    · rfl
    · obtain ⟨⟨i, k⟩, _, rfl⟩ := Finset.mem_image.mp hy
      have hn : pick (triple j i) ≠ (j, i) := fun h' => h _ (congrArg Prod.fst h')
      change position (swapSlot triple pick (.inr (j, i))) k = position (.inr (j, i)) k
      simp [swapSlot, hn]
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy, he⟩ := Finset.mem_map.mp hx
    have h' : y = x := (hf y hy).symm.trans he
    exact h' ▸ hy
  · intro hx
    exact Finset.mem_map.mpr ⟨x, hx, hf x hx⟩

end WantedExt.Biology.RobinsonFouldsMulTreesWanted.UnitMarker
