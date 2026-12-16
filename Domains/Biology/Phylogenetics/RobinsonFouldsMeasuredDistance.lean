/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.RobinsonFouldsActualCatalogue
public import Domains.Biology.Phylogenetics.RobinsonFouldsCatalogueBound
public import Domains.Biology.Phylogenetics.RobinsonFouldsComplementFamilies

/-!
# The RF distance on the indexed unit-marker trees

The singletons and their complements occur in both trees and cancel. The
remaining sides come in opposite orientations, so the original division by
two counts the disagreements between the anchored nontrivial catalogues.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted.UnitMarker

open scoped symmDiff

private theorem numbered_lower {n m : ℕ} (triple : Fin m → Fin 3 → Fin n) (b : Bool)
    (v : Fin (vertexLabels triple).length) (hv : v ≠ vertexToCode triple hub) :
    (numberedParent triple b v).val < v.val := by
  let w := (vertexToCode triple).symm v
  have hw : vertexToCode triple w = v := (vertexToCode triple).apply_symm_apply v
  have hnr : w ≠ hub := fun h => hv (hw.symm.trans (congrArg (vertexToCode triple) h))
  rw [← hw, numberedParent_at_index]
  exact vertexParent_index_lt b w hnr

/-- **Exact split set of the constructed input.** Use both orientations of the complete
child-side catalogue, with identities from the common typed leaf set.

Source: derived here. -/
theorem splitSides_unitMarkerCatalogue {n m : ℕ} (triple : Fin m → Fin 3 → Fin n) (b : Bool) :
    splitSides (graph (unitMarkerTree triple b))
      (fun x : LeafId n m => vertexToCode triple (leafVertex x)) =
      withComplementSides (catalogueSides b) := by
  classical
  change splitSides (graph (parentTreeCode (vertexLabels triple) (vertexToCode triple hub)
    (numberedParent triple b))) _ = _
  have hr : numberedParent triple b (vertexToCode triple hub) = vertexToCode triple hub := by
    rw [numberedParent_at_index]
    rfl
  rw [splitSides_parentTreeCode hr (numbered_lower triple b), childSides_numberedParent,
    childSides_eq_catalogue, withComplementSides]

private theorem mem_withComplementSides {X : Type} [Fintype X] [DecidableEq X]
    (S : Finset (Finset X)) (s : Finset X) :
    s ∈ withComplementSides S ↔ s ∈ S ∨ sᶜ ∈ S := by
  classical
  unfold withComplementSides
  rw [Finset.mem_union, Finset.mem_image]
  have hh : (∃ a ∈ S, aᶜ = s) ↔ sᶜ ∈ S := by
    constructor
    · rintro ⟨a, ha, rfl⟩
      simpa only [compl_compl] using ha
    · intro hs
      exact ⟨sᶜ, hs, compl_compl s⟩
  rw [hh]

private theorem withComplementSides_catalogue {n m : ℕ}
    [DecidableEq (Finset (LeafId n m))] (b : Bool) :
    withComplementSides (catalogueSides (n := n) (m := m) b) =
      withComplementSides (leafSingletons n m) ∪ withComplementSides (nontrivialSides b) := by
  classical
  ext s
  simp only [mem_withComplementSides, catalogueSides, Finset.mem_union]
  tauto

private theorem leafSingletons_relabel {n m : ℕ} (e : LeafId n m ≃ LeafId n m) :
    (leafSingletons n m).map (relabelSides e) = leafSingletons n m := by
  classical
  ext s
  unfold leafSingletons
  simp only [Finset.mem_image, Finset.mem_map, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, h⟩
    exact ⟨e x, (Finset.map_singleton _ _).symm.trans h⟩
  · rintro ⟨x, rfl⟩
    have h : relabelSides e {e.symm x} = {x} := by
      change Finset.map e.toEmbedding {e.symm x} = {x}
      rw [Finset.map_singleton]
      exact congrArg (fun y : LeafId n m => ({y} : Finset (LeafId n m))) (e.apply_symm_apply x)
    exact ⟨_, ⟨e.symm x, rfl⟩, h⟩

private theorem nontrivial_card_cases {n m : ℕ} (b : Bool) {s : Finset (LeafId n m)}
    (h : s ∈ nontrivialSides b) : s.card = 2 ∨ s.card = 4 ∨ s.card = 13 := by
  classical
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
  rcases i with j | a | ⟨a, i⟩
  · exact Or.inr (Or.inr (branch_card j))
  · exact Or.inr (Or.inl (occurrence_card a))
  · exact Or.inl (cherry_card a _ i)

private theorem nontrivial_no_anchor {n m : ℕ} (b : Bool) {s : Finset (LeafId n m)}
    (h : s ∈ nontrivialSides b) : anchor ∉ s := by
  classical
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
  rcases i with j | a | ⟨a, i⟩ <;>
    simp [nontrivialSide, branch, occurrence, cherry, anchor, marker, position]

private theorem complement_singletons_disjoint {n m : ℕ}
    (hsize : 15 ≤ Fintype.card (LeafId n m)) (A : Finset (Finset (LeafId n m)))
    (ha : ∀ s ∈ A, s.card = 2 ∨ s.card = 4 ∨ s.card = 13) :
    Disjoint (withComplementSides (leafSingletons n m)) (withComplementSides A) := by
  classical
  apply Finset.disjoint_left.mpr
  intro s hT hs
  have ht := (mem_withComplementSides _ _).mp hT
  have hca (r : Finset (LeafId n m)) (hr : r ∈ leafSingletons n m) : r.card = 1 := by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hr
    exact Finset.card_singleton x
  have hcompl : sᶜ.card + s.card = Fintype.card (LeafId n m) := by
    rw [Finset.card_compl]
    exact Nat.sub_add_cancel (Finset.card_le_univ s)
  rcases ht with ht | ht
  · have hc := hca s ht
    rcases (mem_withComplementSides A s).mp hs with hs | hs
    · rcases ha s hs with hh | hh | hh <;> omega
    · rcases ha sᶜ hs with hh | hh | hh <;> omega
  · have hc := hca sᶜ ht
    rcases (mem_withComplementSides A s).mp hs with hs | hs
    · rcases ha s hs with hh | hh | hh <;> omega
    · rcases ha sᶜ hs with hh | hh | hh <;> omega

/-- **The RF distance between the constructed inputs.** For any matching that fixes the
anchor, the exact distance on the encoded graphs is the nontrivial catalogue disagreement.

Source: derived here. -/
theorem unitMarker_ordinaryRF_eq_catalogue {n m : ℕ} (triple : Fin m → Fin 3 → Fin n)
    (e : LeafId n m ≃ LeafId n m) (hz : e anchor = anchor)
    (hsize : 15 ≤ Fintype.card (LeafId n m)) :
    ordinaryRF (graph (unitMarkerTree triple false)) (graph (unitMarkerTree triple true))
      (fun x : LeafId n m => vertexToCode triple (leafVertex x))
      (fun x : LeafId n m => vertexToCode triple (leafVertex (e x))) =
      (differingNontrivialSides e).card := by
  classical
  let p (x : LeafId n m) := vertexToCode triple (leafVertex x)
  let G := graph (unitMarkerTree triple false)
  let H := graph (unitMarkerTree triple true)
  let A := (nontrivialSides false).map (relabelSides e)
  let B : Finset (Finset (LeafId n m)) := nontrivialSides true
  let T := withComplementSides (leafSingletons n m)
  have hr : ordinaryRF G H p (p ∘ e) = ordinaryRF G H (p ∘ e.symm) p := by
    have h := ordinaryRF_relabel G H e (p ∘ e.symm) p
    have hp : (p ∘ e.symm) ∘ e = p := funext fun x => by simp
    rwa [hp] at h
  change ordinaryRF G H p (p ∘ e) = _
  rw [hr]
  have hleft : splitSides G (p ∘ e.symm) = T ∪ withComplementSides A := by
    have hr := splitSides_relabel G e.symm p
    have hs := congrArg (Finset.map (relabelSides e)) hr
    rw [Finset.map_map] at hs
    have he : (relabelSides e.symm).trans (relabelSides e) = Function.Embedding.refl _ := by
      ext s x
      simp [relabelSides, Finset.map_map]
    rw [he, Finset.map_refl] at hs
    change splitSides G (p ∘ e.symm) = T ∪ _
    rw [hs, show splitSides G p = _ from splitSides_unitMarkerCatalogue triple false,
      withComplementSides_catalogue, Finset.map_union, withComplementSides_relabel,
      withComplementSides_relabel, leafSingletons_relabel]
  have hright : splitSides H p = T ∪ withComplementSides B :=
    (splitSides_unitMarkerCatalogue triple true).trans (withComplementSides_catalogue true)
  have hAcard (s : Finset (LeafId n m)) (hs : s ∈ A) :
      s.card = 2 ∨ s.card = 4 ∨ s.card = 13 := by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp hs
    change (t.map e.toEmbedding).card = 2 ∨ (t.map e.toEmbedding).card = 4 ∨
      (t.map e.toEmbedding).card = 13
    simpa only [Finset.card_map] using nontrivial_card_cases false ht
  have ha (s : Finset (LeafId n m)) (hs : s ∈ A) : anchor ∉ s := by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp hs
    intro hmem
    obtain ⟨v, hv, he⟩ := Finset.mem_map.mp hmem
    have hv' : v = anchor := e.injective (he.trans hz.symm)
    exact nontrivial_no_anchor false ht (hv' ▸ hv)
  unfold ordinaryRF
  rw [hleft, hright]
  have hcancel := symmDiff_union_cancel T _ _
    (complement_singletons_disjoint hsize A hAcard)
    (complement_singletons_disjoint hsize B (fun _ hs => nontrivial_card_cases true hs))
  have hh : ((withComplementSides A) ∆ (withComplementSides B)).card / 2 =
      (differingNontrivialSides e).card := by
    unfold withComplementSides
    have hcard := oriented_symmDiff_card A B anchor ha (fun _ hs => nontrivial_no_anchor true hs)
    have h' := congrArg (fun k : ℕ => k / 2) hcard
    simp only [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at h'
    convert h' using 8
    ext s
    simp only [differingNontrivialSides, Finset.mem_symmDiff, mapSides, A, B, relabelSides]
  have hcount := (congrArg (fun s : Finset (Finset (LeafId n m)) => s.card / 2) hcancel).trans hh
  convert hcount using 5

end WantedExt.Biology.RobinsonFouldsMulTreesWanted.UnitMarker
