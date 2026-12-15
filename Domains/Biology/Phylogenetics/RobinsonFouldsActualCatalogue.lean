/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.RobinsonFouldsAncestryTable
public import Domains.Biology.Phylogenetics.RobinsonFouldsCatalogue
import Mathlib.Tactic.FinCases

/-!
# Identifying the actual child sides of the unit-marker trees

The parent chains identify child sides as singletons, complete triple
branches, complete occurrences, or declared cherries. The classification
is for the graph on the original edge list, not an auxiliary tree distance.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted.UnitMarker

private theorem exists_fin4 (P : Fin 4 → Prop) : (∃ i, P i) ↔ P 0 ∨ P 1 ∨ P 2 ∨ P 3 := by
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr (Or.inl hi))
    · exact Or.inr (Or.inr (Or.inr hi))
  · rintro (h | h | h | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩

private theorem gadgetLeaf_inj : Function.Injective gadgetLeaf := by
  intro i j h
  apply Fin.ext
  have he := congrArg Fin.val h
  change i.val + 3 = j.val + 3 at he
  omega

private theorem eq_gadgetLeaf_ne_zero (k : Fin 4) : gadgetLeaf k ≠ 0 := by
  intro h
  have he := congrArg Fin.val h
  change k.val + 3 = 0 at he
  omega

private theorem cherryNode_ne_root (b : Bool) (k : Fin 4) : cherryNode b k ≠ 0 :=
  (by decide : ∀ b : Bool, ∀ k : Fin 4, cherryNode b k ≠ 0) b k

private theorem cherryNode_ne_leaf (b : Bool) (a k : Fin 4) : cherryNode b a ≠ gadgetLeaf k :=
  (by decide : ∀ b : Bool, ∀ a k : Fin 4, cherryNode b a ≠ gadgetLeaf k) b a k

/-- **Index of the `i`th cherry parent.** Its value is one greater than the cherry index.

Source: derived here. -/
def cherryVertexIndex (i : Fin 2) : Fin 7 := ⟨i.val + 1, by omega⟩

private theorem cherryVertexIndex_ne_zero (i : Fin 2) : cherryVertexIndex i ≠ 0 := by
  intro h
  have he := congrArg Fin.val h
  change i.val + 1 = 0 at he
  omega

private theorem gadgetLeaf_ne_cherryVertexIndex (k : Fin 4) (i : Fin 2) :
    gadgetLeaf k ≠ cherryVertexIndex i := by
  intro h
  have he := congrArg Fin.val h
  change k.val + 3 = i.val + 1 at he
  have hi := i.isLt
  omega

private noncomputable def typedSide {n m : ℕ} (b : Bool) (v : Vertex n m) :
    Finset (LeafId n m) := by
  classical
  exact Finset.univ.filter fun x => leafVertex x ∈ parentDescendants (vertexParent b) v

private theorem typedSide_mem {n m : ℕ} (b : Bool) (v : Vertex n m) (hv : v ≠ hub)
    (x : LeafId n m) : x ∈ typedSide b v ↔ ancestryEntry b x 0 = v ∨ ancestryEntry b x 1 = v ∨
      ancestryEntry b x 2 = v ∨ ancestryEntry b x 3 = v := by
  unfold typedSide
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, leaf_descends_iff_ancestryEntry b x v hv,
    exists_fin4]

private theorem typedSide_designatedLeaf {n m : ℕ} (b : Bool) (l : LeafId n m) :
    typedSide b (leafVertex l) = {l} := by
  have hn : leafVertex l ≠ hub := by
    rcases l with u | j | ⟨s | ⟨j, i⟩, k⟩ <;> simp [leafVertex, hub]
  ext x
  rw [typedSide_mem b _ hn]
  rcases x with u | j | ⟨s | ⟨j, i⟩, k⟩ <;>
    rcases l with w | a | ⟨t | ⟨a, r⟩, p⟩ <;>
    simp [ancestryEntry, leafVertex, junction, hub, gadgetVertex, occurrenceParent,
      cherryNode_ne_leaf, (eq_gadgetLeaf_ne_zero _).symm,
      gadgetLeaf_inj.eq_iff, and_assoc]

private theorem typedSide_branch {n m : ℕ} (b : Bool) (j : Fin m) :
    typedSide b (junction j : Vertex n m) = branch j := by
  have hn : (junction j : Vertex n m) ≠ hub := by simp [junction, hub]
  ext x
  rw [typedSide_mem b _ hn, branch, Finset.mem_insert, Finset.mem_image]
  rcases x with u | a | ⟨s | ⟨a, i⟩, p⟩ <;>
    simp [ancestryEntry, leafVertex, junction, hub, gadgetVertex, occurrenceParent, position,
      marker, and_assoc, eq_comm]

private theorem typedSide_occurrence {n m : ℕ} (b : Bool) (s : Slot n m) :
    typedSide b (gadgetVertex s 0) = occurrence s := by
  have hn : gadgetVertex s 0 ≠ hub := by
    rcases s with a | ⟨j, i⟩ <;> simp [gadgetVertex, hub]
  ext x
  rw [typedSide_mem b _ hn, occurrence, Finset.mem_image]
  rcases x with u | a | ⟨t | ⟨a, i⟩, p⟩ <;>
    rcases s with z | ⟨j, r⟩ <;>
    simp [ancestryEntry, leafVertex, junction, hub, gadgetVertex, occurrenceParent, position,
      eq_gadgetLeaf_ne_zero, cherryNode_ne_root, and_assoc] <;> grind only

private theorem cherryNode_mem_index (b : Bool) (k : Fin 4) (i : Fin 2) :
    cherryNode b k = cherryVertexIndex i ↔ k ∈ cherryPositions b i := cherryNode_eq_iff_mem

private theorem typedSide_cherry {n m : ℕ} (b : Bool) (s : Slot n m) (i : Fin 2) :
    typedSide b (gadgetVertex s (cherryVertexIndex i)) = cherry s (slotPattern b s) i := by
  have hn : gadgetVertex s (cherryVertexIndex i) ≠ hub := by
    rcases s with a | ⟨j, k⟩ <;> simp [gadgetVertex, hub]
  ext x
  rw [typedSide_mem b _ hn, cherry, Finset.mem_image]
  rcases x with u | a | ⟨t | ⟨a, p⟩, k⟩ <;>
    rcases s with z | ⟨j, r⟩ <;>
    simp [ancestryEntry, leafVertex, junction, hub, gadgetVertex, occurrenceParent, position,
      (gadgetLeaf_ne_cherryVertexIndex _ _).symm, (cherryVertexIndex_ne_zero _).symm,
      cherryNode_mem_index, slotPattern, and_assoc, and_comm, eq_comm]

/-- **The child vertex representing a nontrivial split.**

Source: derived here. -/
def nontrivialChild {n m : ℕ} : SideIndex n m → Vertex n m
  | .inl j => junction j
  | .inr (.inl s) => gadgetVertex s 0
  | .inr (.inr (s, i)) => gadgetVertex s (cherryVertexIndex i)

private theorem nontrivialChild_ne_hub {n m : ℕ} (i : SideIndex n m) : nontrivialChild i ≠ hub := by
  rcases i with j | (a | ⟨j, r⟩) | ⟨a | ⟨j, r⟩, k⟩ <;>
    simp [nontrivialChild, hub, junction, gadgetVertex]

private theorem typedSide_nontrivialChild {n m : ℕ} (b : Bool) (i : SideIndex n m) :
    typedSide b (nontrivialChild i) = nontrivialSide b i := by
  rcases i with j | s | ⟨s, k⟩
  · exact typedSide_branch b j
  · exact typedSide_occurrence b s
  · exact typedSide_cherry b s k

private theorem all_nonroot_vertices {n m : ℕ} (x : Vertex n m) (hn : x ≠ hub) :
    (∃ l, leafVertex l = x) ∨ ∃ i, nontrivialChild i = x := by
  rcases x with v | ⟨s, v⟩ | ⟨j, v | ⟨k, v⟩⟩
  · fin_cases v
    · exact (hn rfl).elim
    · exact Or.inl ⟨anchor, rfl⟩
  · fin_cases v
    · exact Or.inr ⟨.inr (.inl (.inl s)), rfl⟩
    · exact Or.inr ⟨.inr (.inr (.inl s, 0)), rfl⟩
    · exact Or.inr ⟨.inr (.inr (.inl s, 1)), rfl⟩
    · exact Or.inl ⟨position (.inl s) 0, rfl⟩
    · exact Or.inl ⟨position (.inl s) 1, rfl⟩
    · exact Or.inl ⟨position (.inl s) 2, rfl⟩
    · exact Or.inl ⟨position (.inl s) 3, rfl⟩
  · fin_cases v
    · exact Or.inr ⟨.inl j, rfl⟩
    · exact Or.inl ⟨marker j, rfl⟩
  · fin_cases v
    · exact Or.inr ⟨.inr (.inl (.inr (j, k))), rfl⟩
    · exact Or.inr ⟨.inr (.inr (.inr (j, k), 0)), rfl⟩
    · exact Or.inr ⟨.inr (.inr (.inr (j, k), 1)), rfl⟩
    · exact Or.inl ⟨position (.inr (j, k)) 0, rfl⟩
    · exact Or.inl ⟨position (.inr (j, k)) 1, rfl⟩
    · exact Or.inl ⟨position (.inr (j, k)) 2, rfl⟩
    · exact Or.inl ⟨position (.inr (j, k)) 3, rfl⟩

/-- **The leaf singleton family.** These are the pendant-edge child sides.

Source: derived here. -/
noncomputable def leafSingletons (n m : ℕ) : Finset (Finset (LeafId n m)) := by
  classical
  exact Finset.univ.image fun l => {l}

/-- **The catalogue of child sides.** It combines the singleton family with the nontrivial sides.

Source: derived here. -/
noncomputable def catalogueSides {n m : ℕ} (b : Bool) : Finset (Finset (LeafId n m)) := by
  classical
  exact leafSingletons n m ∪ nontrivialSides b

/-- **Exact child-side catalogue.** The tree's child sides consist of the pendant-edge
singletons and the three declared nontrivial families.

Source: derived here. -/
theorem childSides_eq_catalogue {n m : ℕ} (b : Bool) :
    childSides hub (vertexParent b) (leafVertex : LeafId n m → Vertex n m) =
      catalogueSides b := by
  classical
  unfold catalogueSides
  ext S
  have h : S ∈ childSides hub (vertexParent b) (leafVertex : LeafId n m → Vertex n m) ↔
      ∃ v : Vertex n m, v ≠ hub ∧ typedSide b v = S := by
    simp only [childSides, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      typedSide]
  rw [h, Finset.mem_union]
  constructor
  · rintro ⟨v, hv, rfl⟩
    rcases all_nonroot_vertices v hv with ⟨l, rfl⟩ | ⟨i, rfl⟩
    · exact Or.inl (Finset.mem_image.mpr
        ⟨l, Finset.mem_univ _, (typedSide_designatedLeaf b l).symm⟩)
    · exact Or.inr (Finset.mem_image.mpr
        ⟨i, Finset.mem_univ _, (typedSide_nontrivialChild b i).symm⟩)
  · rintro (hs | hs)
    · obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hs
      refine ⟨leafVertex l, ?_, typedSide_designatedLeaf b l⟩
      rcases l with u | j | ⟨s | ⟨j, r⟩, k⟩ <;> simp [leafVertex, hub]
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs
      exact ⟨nontrivialChild i, nontrivialChild_ne_hub i, typedSide_nontrivialChild b i⟩

end WantedExt.Biology.RobinsonFouldsMulTreesWanted.UnitMarker
