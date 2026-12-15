/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma

/-!
# Leaves and unique branch markers in the RF reduction

An occurrence of an element has four distinguishable positions, even though
its labels are reused at other occurrences. A branch marker and the distinct
elements of a triple make a preserved branch's leaf matching rigid. The
rigidity lemma below makes no assumption that other occurrences stay intact.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted.UnitMarker

-- Each element has one left occurrence, and each triple has three right occurrences.
abbrev Slot (n m : ℕ) := Fin n ⊕ (Fin m × Fin 3)

-- Leaf identities distinguish the root anchor, the branch markers, and all four positions in
-- every occurrence.
abbrev LeafId (n m : ℕ) := Unit ⊕ (Fin m ⊕ (Slot n m × Fin 4))

-- The original labels identify positions of the same element across occurrences.
abbrev LeafLabel (n m : ℕ) := Unit ⊕ (Fin m ⊕ (Fin n × Fin 4))

-- The unique leaf used to orient the unrooted splits.
def anchor {n m : ℕ} : LeafId n m := .inl ()

-- The label of the pendant marker of a triple appears at exactly that leaf.
def marker {n m : ℕ} (j : Fin m) : LeafId n m := .inr (.inl j)

-- The leaf at position `k` in a particular occurrence.
def position {n m : ℕ} (s : Slot n m) (k : Fin 4) : LeafId n m := .inr (.inr (s, k))

-- The element attached to a left or right occurrence.
def element {n m : ℕ} (triple : Fin m → Fin 3 → Fin n) : Slot n m → Fin n
  | .inl s => s
  | .inr (j, i) => triple j i

/-- **Labels of the anchor, markers, and occurrence positions.**
Map distinct leaf identities to their original, possibly repeated labels.

Source: introduced here. -/
def leafTag {n m : ℕ} (triple : Fin m → Fin 3 → Fin n) : LeafId n m → LeafLabel n m
  | .inl z => .inl z
  | .inr (.inl j) => .inr (.inl j)
  | .inr (.inr (s, k)) => .inr (.inr (element triple s, k))

-- The four leaves of one occurrence.
def occurrence {n m : ℕ} (s : Slot n m) : Finset (LeafId n m) :=
  Finset.univ.image (position s)

-- The nontrivial side of the hub edge to a triple junction, away from the hub.
def branch {n m : ℕ} (j : Fin m) : Finset (LeafId n m) :=
  insert (marker j) ((Finset.univ : Finset (Fin 3 × Fin 4)).image
    fun v => position (.inr (j, v.1)) v.2)

-- The two possible cherry families use different pairs of the same four positions.
def cherryPositions (crossed : Bool) (i : Fin 2) : Finset (Fin 4) :=
  if crossed then
    if i = 0 then {0, 2} else {1, 3}
  else
    if i = 0 then {0, 1} else {2, 3}

-- The two leaves at the indicated cherry of an occurrence.
def cherry {n m : ℕ} (s : Slot n m) (crossed : Bool) (i : Fin 2) : Finset (LeafId n m) :=
  (cherryPositions crossed i).image (position s)

/-- **The two gadget patterns have different cherries.**
A straight cherry and a crossed cherry do not have the same pair of positions.

Source: derived here. -/
theorem straight_ne_crossed (i j : Fin 2) :
    cherryPositions false i ≠ cherryPositions true j := by
  exact (by decide : ∀ i j : Fin 2, cherryPositions false i ≠ cherryPositions true j) i j

private theorem branch_members {n m : ℕ} (j : Fin m) (v : LeafId n m) :
    v ∈ branch j ↔ v = marker j ∨ ∃ i k, v = position (.inr (j, i)) k := by
  simp only [branch, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro (rfl | ⟨⟨i, k⟩, hk⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨i, k, hk.symm⟩
  · rintro (rfl | ⟨i, k, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨⟨i, k⟩, rfl⟩

private theorem right_unique_in_branch {n m : ℕ} (triple : Fin m → Fin 3 → Fin n)
    (j : Fin m) (htr : Function.Injective (triple j)) (i : Fin 3) (k : Fin 4)
    {v : LeafId n m} (hv : v ∈ branch j)
    (htag : leafTag triple v = leafTag triple (position (.inr (j, i)) k)) :
    v = position (.inr (j, i)) k := by
  rcases (branch_members j v).mp hv with rfl | ⟨l, r, rfl⟩
  · simp [leafTag, marker, position] at htag
  · simp only [leafTag, position, element, Sum.inr.injEq, Prod.mk.injEq] at htag
    rw [htr htag.1, htag.2]

/-- **Preserving a branch fixes each occurrence leaf.**
If a branch's entire leaf set is preserved, each occurrence leaf in it is fixed.
This follows from unique positions and distinct elements within that branch alone.

Source: derived here. -/
theorem preserved_branch_fixes_leaves {n m : ℕ} (triple : Fin m → Fin 3 → Fin n)
    (e : LeafId n m ≃ LeafId n m) (htags : ∀ v, leafTag triple (e v) = leafTag triple v)
    (j : Fin m) (htr : Function.Injective (triple j))
    (hbranch : (branch j).map e.toEmbedding = branch j) (i : Fin 3) (k : Fin 4) :
    e (position (.inr (j, i)) k) = position (.inr (j, i)) k := by
  apply right_unique_in_branch triple j htr i k _ (htags _)
  rw [← hbranch]
  apply Finset.mem_map.mpr
  exact ⟨_, (branch_members j _).mpr (Or.inr ⟨i, k, rfl⟩), rfl⟩

/-- **Preserved right occurrences fix the corresponding left copy.**
For an element incident only to preserved branches, the left occurrence is also fixed
position by position under any permitted leaf bijection.

Source: derived here. -/
theorem preserved_occurrences_fix_left {n m : ℕ} (triple : Fin m → Fin 3 → Fin n)
    (e : LeafId n m ≃ LeafId n m) (htags : ∀ v, leafTag triple (e v) = leafTag triple v)
    (s : Fin n) (k : Fin 4) (htr : ∀ j, Function.Injective (triple j))
    (hbranch : ∀ j i, triple j i = s → (branch j).map e.toEmbedding = branch j) :
    e (position (.inl s) k) = position (.inl s) k := by
  have ht := htags (position (.inl s) k)
  cases he : e (position (.inl s) k) with
  | inl z =>
    rw [he] at ht
    simp [leafTag, position] at ht
  | inr a =>
    cases a with
    | inl j =>
      rw [he] at ht
      simp [leafTag, position] at ht
    | inr a =>
      obtain ⟨o, l⟩ := a
      cases o with
      | inl el =>
        rw [he] at ht
        simp only [leafTag, position, element, Sum.inr.injEq, Prod.mk.injEq] at ht
        rcases ht with ⟨rfl, rfl⟩
        rfl
      | inr q =>
        obtain ⟨j, i⟩ := q
        rw [he] at ht
        simp only [leafTag, position, element, Sum.inr.injEq, Prod.mk.injEq] at ht
        have hfixed := preserved_branch_fixes_leaves triple e htags j (htr j)
          (hbranch j i ht.1) i l
        have hh := e.injective (he.trans hfixed.symm)
        simp [position] at hh

end WantedExt.Biology.RobinsonFouldsMulTreesWanted.UnitMarker
