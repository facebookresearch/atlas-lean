/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.FunctionalDependencies
public import Mathlib.Data.Fintype.Sum

/-!
# Simultaneous hypergraph profiles for functional dependencies

Given a family of hypergraphs on a common vertex set, put one new attribute in the schema for
each index. A relation realizes the family when a nontrivial dependency to an index attribute
holds exactly when the vertex part of its determinant meets every edge at that index. No
nontrivial dependency to a vertex attribute holds in the constructed relation.
-/

@[expose] public section

namespace Cslib.Databases.FDHypergraphProfile

variable {A I : Type*}

/-- The two kinds of columns in the constructed relation. -/
abbrev Attr (A I : Type*) := A ⊕ I

/-- In our encoding, `none` is an ordinary zero value, not SQL NULL.
The left summand tags edges, and the right summand carries the marker and bump values. -/
abbrev Value (A I : Type*) := Option ((I × Finset A) ⊕ Bool)

/-- Rows have a value at every vertex and index attribute. -/
abbrev Row (A I : Type*) := Attr A I → Value A I

/-- The row whose entries are all zero. -/
def zeroRow : Row A I := fun _ => none

/-- The row tagging the edge at its vertices and marking just its own index. -/
def edgeRow [DecidableEq A] [DecidableEq I] (i : I) (E : Finset A) : Row A I
  | .inl a => if a ∈ E then some (.inl (i, E)) else none
  | .inr j => if j = i then some (.inr true) else none

/-- The row that differs from the zero row just at a given vertex. -/
def bumpRow [DecidableEq A] (a : A) : Row A I
  | .inl b => if b = a then some (.inr false) else none
  | .inr _ => none

/-- The finite relation with the zero row, a bump row for every vertex and one tagged row for
every indexed edge. -/
def relationOf [Fintype A] [Fintype I] [DecidableEq A] [DecidableEq I]
    (H : I → Finset (Finset A)) : Finset (Row A I) :=
  insert zeroRow ((Finset.univ.image bumpRow) ∪
    (Finset.univ.biUnion fun i => (H i).image (edgeRow i)))

/-- The vertex part of the determinant meets every edge at the given index. -/
def Hits (H : I → Finset (Finset A)) (X : Finset (Attr A I)) (i : I) : Prop :=
  ∀ E ∈ H i, ∃ a ∈ E, Sum.inl a ∈ X

/-- The nontrivial singleton-right-side FD profile is false at a vertex attribute.
At an index attribute, it says the vertex part of the determinant meets every edge
at that index. -/
def Profile (H : I → Finset (Finset A)) (X : Finset (Attr A I)) : Attr A I → Prop
  | .inl _ => False
  | .inr i => Hits H X i

private theorem edge_vertex_on [DecidableEq A] [DecidableEq I]
    {i : I} {E : Finset A} {a : A} (ha : a ∈ E) :
    edgeRow i E (.inl a) = some (.inl (i, E)) := ite_eq_left ha

private theorem edge_vertex_off [DecidableEq A] [DecidableEq I]
    {i : I} {E : Finset A} {a : A} (ha : a ∉ E) :
    edgeRow i E (.inl a) = none := ite_eq_right ha

private theorem edge_index_on [DecidableEq A] [DecidableEq I] (i : I) (E : Finset A) :
    edgeRow i E (.inr i) = some (.inr true) := ite_eq_left rfl

private theorem edge_index_off [DecidableEq A] [DecidableEq I]
    {i j : I} {E : Finset A} (h : j ≠ i) : edgeRow i E (.inr j) = none := ite_eq_right h

private theorem bump_vertex_on [DecidableEq A] (a : A) :
    (bumpRow a : Row A I) (.inl a) = some (.inr false) := ite_eq_left rfl

private theorem bump_vertex_off [DecidableEq A] {a b : A} (h : b ≠ a) :
    (bumpRow a : Row A I) (.inl b) = none := ite_eq_right h

private theorem bump_zero_off [DecidableEq A] {a : A} {b : Attr A I} (h : b ≠ .inl a) :
    bumpRow a b = none := by
  cases b with
  | inl c => exact bump_vertex_off (fun he => h (congrArg Sum.inl he))
  | inr _ => rfl

private theorem zero_mem [Fintype A] [Fintype I] [DecidableEq A] [DecidableEq I]
    (H : I → Finset (Finset A)) : zeroRow ∈ relationOf H := Finset.mem_insert_self _ _

private theorem bump_mem [Fintype A] [Fintype I] [DecidableEq A] [DecidableEq I]
    (H : I → Finset (Finset A)) (a : A) : bumpRow a ∈ relationOf H :=
  Finset.mem_insert_of_mem (Finset.mem_union_left _
    (Finset.mem_image_of_mem bumpRow (Finset.mem_univ a)))

private theorem edge_mem [Fintype A] [Fintype I] [DecidableEq A] [DecidableEq I]
    {H : I → Finset (Finset A)} {i : I} {E : Finset A} (hE : E ∈ H i) :
    edgeRow i E ∈ relationOf H :=
  Finset.mem_insert_of_mem (Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem (edgeRow i) hE⟩))

private theorem row_cases [Fintype A] [Fintype I] [DecidableEq A] [DecidableEq I]
    {H : I → Finset (Finset A)} {t : Row A I} (ht : t ∈ relationOf H) :
    t = zeroRow ∨ (∃ a : A, t = bumpRow a) ∨ ∃ i : I, ∃ E ∈ H i, t = edgeRow i E := by
  change t ∈ insert zeroRow ((Finset.univ.image bumpRow) ∪
    (Finset.univ.biUnion fun i => (H i).image (edgeRow i))) at ht
  rcases Finset.mem_insert.mp ht with hz | hr
  · exact Or.inl hz
  · rcases Finset.mem_union.mp hr with hb | he
    · obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hb
      exact Or.inr (Or.inl ⟨a, ha.symm⟩)
    · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp he
      obtain ⟨E, hE, h⟩ := Finset.mem_image.mp hi
      exact Or.inr (Or.inr ⟨i, E, hE, h.symm⟩)

private theorem row_eq_of_tag [Fintype A] [Fintype I] [DecidableEq A] [DecidableEq I]
    {H : I → Finset (Finset A)} {t : Row A I} (ht : t ∈ relationOf H)
    {i : I} {E : Finset A} {a : A} (h : t (.inl a) = some (.inl (i, E))) :
    t = edgeRow i E := by
  rcases row_cases ht with hz | ⟨b, hb⟩ | ⟨j, S, _, he⟩
  · subst t
    change (none : Value A I) = some (Sum.inl (i, E)) at h
    cases h
  · subst t
    by_cases hab : a = b
    · subst b
      rw [bump_vertex_on] at h
      cases Option.some.inj h
    · rw [bump_vertex_off hab] at h
      cases h
  · subst t
    by_cases ha : a ∈ S
    · rw [edge_vertex_on ha] at h
      have htag : (j, S) = (i, E) := Sum.inl.inj (Option.some.inj h)
      exact congrArg (fun p : I × Finset A => edgeRow p.1 p.2) htag
    · rw [edge_vertex_off ha] at h
      cases h

private theorem index_row_cases [Fintype A] [Fintype I] [DecidableEq A] [DecidableEq I]
    {H : I → Finset (Finset A)} {t : Row A I} (ht : t ∈ relationOf H) (i : I) :
    (∃ E ∈ H i, t = edgeRow i E) ∨ t (.inr i) = none := by
  rcases row_cases ht with hz | ⟨b, hb⟩ | ⟨j, S, hS, he⟩
  · subst t
    exact Or.inr rfl
  · subst t
    exact Or.inr rfl
  · by_cases hj : j = i
    · subst j
      exact Or.inl ⟨S, hS, he⟩
    · subst t
      exact Or.inr (edge_index_off (Ne.symm hj))

private theorem eq_of_agree_on_hit [Fintype A] [Fintype I] [DecidableEq A] [DecidableEq I]
    {H : I → Finset (Finset A)} {X : Finset (Attr A I)} {i : I} {E : Finset A}
    (hhit : Hits H X i) (hE : E ∈ H i) {t : Row A I} (ht : t ∈ relationOf H)
    (h : ∀ b ∈ X, edgeRow i E b = t b) : t = edgeRow i E := by
  obtain ⟨a, ha, haX⟩ := hhit E hE
  exact row_eq_of_tag ht ((h (.inl a) haX).symm.trans (edge_vertex_on ha))

private theorem holds_at_index_of_hits [Fintype A] [Fintype I] [DecidableEq A] [DecidableEq I]
    {H : I → Finset (Finset A)} {X : Finset (Attr A I)} {i : I} (h : Hits H X i) :
    (⟨X, {Sum.inr i}⟩ : FD (Attr A I)).HoldsIn (relationOf H : Set (Row A I)) := by
  intro t ht u hu hag b hb
  have he : b = Sum.inr i := Finset.mem_singleton.mp hb
  subst b
  have ht' := Finset.mem_coe.mp ht
  have hu' := Finset.mem_coe.mp hu
  rcases index_row_cases ht' i with ⟨E, hE, rfl⟩ | htn
  · exact congrArg (fun w : Row A I => w (.inr i)) (eq_of_agree_on_hit h hE hu' hag).symm
  · rcases index_row_cases hu' i with ⟨E, hE, rfl⟩ | hun
    · have heq := eq_of_agree_on_hit h hE ht' (fun b hb => (hag b hb).symm)
      exact congrArg (fun w : Row A I => w (.inr i)) heq
    · exact htn.trans hun.symm

private theorem hits_of_holds_at_index [Fintype A] [Fintype I] [DecidableEq A] [DecidableEq I]
    {H : I → Finset (Finset A)} {X : Finset (Attr A I)} {i : I} (hi : Sum.inr i ∉ X)
    (h : (⟨X, {Sum.inr i}⟩ : FD (Attr A I)).HoldsIn (relationOf H : Set (Row A I))) :
    Hits H X i := by
  intro E hE
  by_contra hmiss
  have hag : ∀ b ∈ X, zeroRow b = edgeRow i E b := by
    intro b hb
    cases b with
    | inl a => exact (edge_vertex_off (fun ha => hmiss ⟨a, ha, hb⟩)).symm
    | inr j =>
      have hj : j ≠ i := by
        intro hji
        subst j
        exact hi hb
      exact (edge_index_off (E := E) hj).symm
  have he := h zeroRow (Finset.mem_coe.mpr (zero_mem H))
    (edgeRow i E) (Finset.mem_coe.mpr (edge_mem hE)) hag (.inr i) (Finset.mem_singleton_self _)
  change none = edgeRow i E (.inr i) at he
  rw [edge_index_on] at he
  cases he

private theorem not_holds_at_vertex [Fintype A] [Fintype I] [DecidableEq A] [DecidableEq I]
    {H : I → Finset (Finset A)} {X : Finset (Attr A I)} {a : A} (ha : Sum.inl a ∉ X) :
    ¬ (⟨X, {Sum.inl a}⟩ : FD (Attr A I)).HoldsIn (relationOf H : Set (Row A I)) := by
  intro h
  have hag : ∀ b ∈ X, zeroRow b = bumpRow a b :=
    fun _ hb => (bump_zero_off (fun he => ha (he ▸ hb))).symm
  have he := h zeroRow (Finset.mem_coe.mpr (zero_mem H))
    (bumpRow a) (Finset.mem_coe.mpr (bump_mem H a)) hag (.inl a) (Finset.mem_singleton_self _)
  change none = bumpRow a (Sum.inl a : Attr A I) at he
  rw [bump_vertex_on] at he
  cases he

/-- For finite vertex and index types, a singleton-right-side FD holds in the constructed
relation exactly when its right-side attribute belongs to the determinant, or when that
attribute is an index and the vertex part of the determinant meets every edge at that index.
Compare Bläsius, Friedrich and Schirneck, *The Complexity of Dependency Detection and Discovery
in Relational Databases*, arXiv:2103.13331 (2021), the reverse construction in the proof of
Lemma 9; the formulation for all determinants, including the trivial and vertex cases, is
derived here. -/
theorem holdsIn_profile_iff [Fintype A] [Fintype I] [DecidableEq A] [DecidableEq I]
    (H : I → Finset (Finset A)) (X : Finset (Attr A I)) (b : Attr A I) :
    (⟨X, {b}⟩ : FD (Attr A I)).HoldsIn (relationOf H : Set (Row A I)) ↔
      b ∈ X ∨ Profile H X b := by
  by_cases hb : b ∈ X
  · constructor
    · intro _
      exact Or.inl hb
    · intro _ t _ u _ h a ha
      have he : a = b := Finset.mem_singleton.mp ha
      subst a
      exact h b hb
  · constructor
    · intro h
      apply Or.inr
      cases b with
      | inl _ => exact not_holds_at_vertex hb h
      | inr _ => exact hits_of_holds_at_index hb h
    · rintro (h | h)
      · exact (hb h).elim
      · cases b with
        | inl _ => exact False.elim h
        | inr _ => exact holds_at_index_of_hits h

end Cslib.Databases.FDHypergraphProfile
