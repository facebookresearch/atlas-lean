/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Connected.PathConnected
import Mathlib.Tactic

/-!
# Components detected by overlapping path-connected members of a cover
-/

public section
open Set Relation
namespace Topology.OffsetComponents

variable {ι E : Type*} [TopologicalSpace E]

lemma cover_join (U : ι → Set E) (c : ι → E) (hc : ∀ i, c i ∈ U i)
    (pc : ∀ i, IsPathConnected (U i)) {a b : ι}
    (walk : EqvGen (fun i j => (U i ∩ U j).Nonempty) a b) : JoinedIn (⋃ i, U i) (c a) (c b) := by
  induction walk with
  | rel i j hit =>
    obtain ⟨p, hi, hj⟩ := hit
    exact (((pc i).joinedIn _ (hc i) _ hi).mono (subset_iUnion U i)).trans
      (((pc j).joinedIn _ hj _ (hc j)).mono (subset_iUnion U j))
  | refl i => exact .refl (mem_iUnion.mpr ⟨i, hc i⟩)
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ h k => exact h.trans k

-- The two parts may be open in the ambient space or closed in it; compact closed ball
-- covers later use the latter alternative. No local finiteness of a closed cover is implicit.
lemma split_components {D U V : Set E} {x : E} (hx : x ∈ U) (eq : D = U ∪ V)
    (dis : Disjoint U V) (sep : IsOpen U ∧ IsOpen V ∨ IsClosed U ∧ IsClosed V)
    (reach : U ⊆ pathComponentIn D x) :
    connectedComponentIn D x = U ∧ pathComponentIn D x = U := by
  have xd : x ∈ D := eq ▸ Or.inl hx
  let K := connectedComponentIn D x
  have sub : K ⊆ U ∪ V := eq ▸ connectedComponentIn_subset D x
  have base : (K ∩ U).Nonempty := ⟨x, mem_connectedComponentIn xd, hx⟩
  have ku : K ⊆ U := by
    rcases sep with ⟨ou, ov⟩ | ⟨cu, cv⟩
    · exact isPreconnected_connectedComponentIn.subset_left_of_subset_union ou ov dis sub base
    · intro y hy; rcases sub hy with h | h; · exact h
      obtain ⟨z, _, zu, zv⟩ := isPreconnected_closed_iff.mp isPreconnected_connectedComponentIn
        U V cu cv sub base ⟨y, hy, h⟩
      exact (disjoint_left.mp dis zu zv).elim
  have pk : pathComponentIn D x ⊆ K := (isPathConnected_pathComponentIn xd).isConnected.2
    |>.subset_connectedComponentIn (mem_pathComponentIn_self xd) pathComponentIn_subset
  exact ⟨ku.antisymm (reach.trans pk), (pk.trans ku).antisymm reach⟩

lemma grouped_components (U : ι → Set E) (c : ι → E) (hc : ∀ i, c i ∈ U i)
    (pc : ∀ i, IsPathConnected (U i)) (a : ι)
    :
    let R := EqvGen (fun i j => (U i ∩ U j).Nonempty)
    let P := ⋃ i ∈ {i | R a i}, U i
    let Q := ⋃ i ∈ {i | ¬ R a i}, U i
    (IsOpen P ∧ IsOpen Q ∨ IsClosed P ∧ IsClosed Q) →
    connectedComponentIn (⋃ i, U i) (c a) = P ∧ pathComponentIn (⋃ i, U i) (c a) = P := by
  classical
  intro R P Q sep
  apply split_components (V := Q) (mem_iUnion₂.mpr ⟨a, EqvGen.refl a, hc a⟩)
  · ext z; constructor
    · intro hz; obtain ⟨i, hi⟩ := mem_iUnion.mp hz; by_cases e : R a i
      · exact Or.inl (mem_iUnion₂.mpr ⟨i, e, hi⟩)
      · exact Or.inr (mem_iUnion₂.mpr ⟨i, e, hi⟩)
    · rintro (h | h) <;> obtain ⟨i, _, hi⟩ := mem_iUnion₂.mp h <;> exact mem_iUnion.mpr ⟨i, hi⟩
  · apply disjoint_left.mpr; intro z hp hq
    obtain ⟨i, hi, hz⟩ := mem_iUnion₂.mp hp; obtain ⟨j, hj, kz⟩ := mem_iUnion₂.mp hq
    exact hj (EqvGen.trans _ _ _ hi (EqvGen.rel _ _ ⟨z, hz, kz⟩))
  · exact sep
  · intro p hp; obtain ⟨i, hi, hz⟩ := mem_iUnion₂.mp hp
    exact (cover_join U c hc pc hi).trans (((pc i).joinedIn _ (hc i) _ hz).mono (subset_iUnion U i))

/-- **Overlapping open path-connected sets describe the components of their union.**
Cover a space's subset by open path-connected sets with one marked point in each. The connected
component and the path component through a marked point both equal the union of the members
reachable from its member by a finite chain of intersecting members.

Source: Derived here in connection with O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§14, Problem 14.17, printed p. 79. -/
theorem cover_components (U : ι → Set E) (c : ι → E) (hc : ∀ i, c i ∈ U i)
    (pc : ∀ i, IsPathConnected (U i)) (a : ι)
    (openU : ∀ i, IsOpen (U i)) :
    let R := EqvGen (fun i j => (U i ∩ U j).Nonempty)
    let P := ⋃ i ∈ {i | R a i}, U i
    connectedComponentIn (⋃ i, U i) (c a) = P ∧ pathComponentIn (⋃ i, U i) (c a) = P := by
  apply grouped_components U c hc pc a
  exact Or.inl ⟨isOpen_iUnion fun i => isOpen_iUnion fun _ => openU i,
    isOpen_iUnion fun i => isOpen_iUnion fun _ => openU i⟩

end Topology.OffsetComponents
