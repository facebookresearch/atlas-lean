/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.RobinsonFouldsMarkerClades

/-!
# Matching cherries in the unit-marker construction

The original labels determine the element and position of each leaf, not its
copy. Thus even a bijection that sends the two leaves of a cherry to different
copies can only match a cherry of the same element and position pattern. A
preserved branch fixes all its leaves, eliminating every such match for an
uncovered element.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted.UnitMarker

private theorem position_injective {n m : ℕ} (s : Slot n m) :
    Function.Injective (position s) := by
  intro i j h
  simpa only [position, Sum.inr.injEq, Prod.mk.injEq, true_and] using h

private theorem cherry_mem {n m : ℕ} {s : Slot n m} {b : Bool} {i : Fin 2}
    {v : LeafId n m} : v ∈ cherry s b i ↔ ∃ k ∈ cherryPositions b i, position s k = v :=
  Finset.mem_image

private theorem position_mem_cherry {n m : ℕ} (s : Slot n m) (b : Bool) (i : Fin 2)
    (k : Fin 4) : position s k ∈ cherry s b i ↔ k ∈ cherryPositions b i := by
  constructor
  · intro h
    obtain ⟨l, hl, he⟩ := cherry_mem.mp h
    rwa [position_injective s he] at hl
  · intro h
    exact cherry_mem.mpr ⟨k, h, rfl⟩

private theorem cherryPositions_nonempty (b : Bool) (i : Fin 2) :
    (cherryPositions b i).Nonempty := by
  exact (by decide : ∀ b : Bool, ∀ i : Fin 2, (cherryPositions b i).Nonempty) b i

private theorem cherryPositions_injective (b : Bool) : Function.Injective (cherryPositions b) := by
  exact (by decide : ∀ b : Bool, Function.Injective (cherryPositions b)) b

private theorem position_tag_eq {n m : ℕ} (triple : Fin m → Fin 3 → Fin n)
    (s t : Slot n m) (k l : Fin 4)
    (h : leafTag triple (position s k) = leafTag triple (position t l)) :
    element triple s = element triple t ∧ k = l := by
  simpa only [leafTag, position, Sum.inr.injEq, Prod.mk.injEq] using h

/-- **A matched cherry fixes the element and position pair.**
A matched cherry must have the same element, orientation pattern, and position pair.
This is derived from the four-label construction without assuming whole copies are matched.

Source: derived here. -/
theorem cherry_match_indices {n m : ℕ} (triple : Fin m → Fin 3 → Fin n)
    (e : LeafId n m ≃ LeafId n m) (htags : ∀ v, leafTag triple (e v) = leafTag triple v)
    {s t : Slot n m} {b c : Bool} {i j : Fin 2}
    (hm : (cherry s b i).map e.toEmbedding = cherry t c j) :
    element triple s = element triple t ∧ b = c ∧ i = j := by
  have hsource (k : Fin 4) (hk : k ∈ cherryPositions b i) :
      ∃ l ∈ cherryPositions c j, position t l = e (position s k) := by
    apply cherry_mem.mp
    rw [← hm]
    exact Finset.mem_map.mpr ⟨_, (position_mem_cherry s b i k).mpr hk, rfl⟩
  obtain ⟨k, hk⟩ := cherryPositions_nonempty b i
  obtain ⟨l, _, hl⟩ := hsource k hk
  have hst := (position_tag_eq triple t s l k ((congrArg (leafTag triple) hl).trans
    (htags (position s k)))).1.symm
  have hset : cherryPositions b i = cherryPositions c j := by
    ext k
    constructor
    · intro hk
      obtain ⟨l, hl, he⟩ := hsource k hk
      have hpos := (position_tag_eq triple t s l k ((congrArg (leafTag triple) he).trans
        (htags (position s k)))).2
      rwa [hpos] at hl
    · intro hk
      have hh : position t k ∈ (cherry s b i).map e.toEmbedding :=
        hm.symm ▸ (position_mem_cherry t c j k).mpr hk
      obtain ⟨w, hw, he⟩ := Finset.mem_map.mp hh
      obtain ⟨l, hl, rfl⟩ := cherry_mem.mp hw
      have hpos := (position_tag_eq triple t s k l ((congrArg (leafTag triple) he).symm.trans
        (htags (position s l)))).2
      rwa [← hpos] at hl
  have hbc : b = c := by
    cases b <;> cases c
    · rfl
    · exact (straight_ne_crossed i j hset).elim
    · exact (straight_ne_crossed j i hset.symm).elim
    · rfl
  subst c
  exact ⟨hst, rfl, cherryPositions_injective b hset⟩

/-- **Fixing an occurrence fixes its cherries.**
A leaf matching that fixes an entire occurrence preserves each cherry in it as a set.

Source: derived here. -/
theorem cherry_map_eq_self {n m : ℕ} (e : LeafId n m ≃ LeafId n m) (s : Slot n m)
    (b : Bool) (i : Fin 2) (h : ∀ k, e (position s k) = position s k) :
    (cherry s b i).map e.toEmbedding = cherry s b i := by
  ext v
  constructor
  · intro hv
    obtain ⟨w, hw, he⟩ := Finset.mem_map.mp hv
    obtain ⟨k, hk, rfl⟩ := cherry_mem.mp hw
    exact cherry_mem.mpr ⟨k, hk, (h k).symm.trans he⟩
  · intro hv
    obtain ⟨k, hk, rfl⟩ := cherry_mem.mp hv
    exact Finset.mem_map.mpr ⟨_, cherry_mem.mpr ⟨k, hk, rfl⟩, h k⟩

-- The two trees choose opposite patterns at every occurrence.
def slotPattern {n m : ℕ} (reverse : Bool) : Slot n m → Bool
  | .inl _ => reverse
  | .inr _ => !reverse

/-- **A fixed occurrence cannot match a cherry across patterns.**
A leaf bijection fixing each position of a source occurrence cannot match any of its
cherries to a cherry in the opposite tree. This is derived here.

Source: derived here. -/
theorem fixed_occurrence_noCherryMatch {n m : ℕ} (triple : Fin m → Fin 3 → Fin n)
    (e : LeafId n m ≃ LeafId n m) (s t : Slot n m) (b : Bool) (i j : Fin 2)
    (hf : ∀ k, e (position s k) = position s k) :
    (cherry s (slotPattern b s) i).map e.toEmbedding ≠ cherry t (slotPattern (!b) t) j := by
  intro hs
  rw [cherry_map_eq_self e s _ i hf] at hs
  obtain ⟨k, hk⟩ := cherryPositions_nonempty (slotPattern b s) i
  have hm : position s k ∈ cherry t (slotPattern (!b) t) j :=
    hs ▸ (position_mem_cherry s _ i k).mpr hk
  obtain ⟨l, _, he⟩ := cherry_mem.mp hm
  have htl : t = s ∧ l = k := by
    simpa only [position, Sum.inr.injEq, Prod.mk.injEq] using he
  have ht : t = s := htl.1
  subst t
  have hb : slotPattern b s = slotPattern (!b) s := by
    have he' : (cherry s (slotPattern b s) i).map (Equiv.refl (LeafId n m)).toEmbedding =
        cherry s (slotPattern (!b) s) j := by simpa using hs
    exact (cherry_match_indices triple (Equiv.refl _) (fun _ => rfl) he').2.1
  cases s <;> cases b <;> simp [slotPattern] at hb

end WantedExt.Biology.RobinsonFouldsMulTreesWanted.UnitMarker
