/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.FunctionalDependencies

/-!
# Unique column combinations and hypergraph transversals

A unique column combination distinguishes the rows of a supplied relation. Its minimal instances
are exactly the minimal hitting sets of the relation's minimal row differences. Conversely, a
finite Sperner family of nonempty edges is the minimal difference family of a finite relation.
-/

@[expose] public section

namespace Cslib.Databases.UniqueColumnCombinations

variable {A V : Type*}

/-- An attribute set is unique on a finite relation over a finite attribute type if any two
rows of the relation that agree on that set agree on every attribute. This formulation, as a
functional dependency with all attributes on the right, is our own. -/
def UniqueOn [Fintype A] (r : Finset (A → V)) (X : Finset A) : Prop :=
  (⟨X, Finset.univ⟩ : FD A).HoldsIn (r : Set (A → V))

/-- The attributes where two rows differ. -/
def difference [Fintype A] [DecidableEq V] (t u : A → V) : Finset A :=
  Finset.univ.filter fun a => t a ≠ u a

/-- The difference hypergraph of a relation has one edge for each difference of distinct rows. -/
def differenceFamily [Fintype A] [DecidableEq V] (r : Finset (A → V)) : Set (Finset A) :=
  {E | ∃ t ∈ r, ∃ u ∈ r, t ≠ u ∧ difference t u = E}

/-- Members of a family that contain no strictly smaller member. -/
def minimalMembers (H : Set (Finset A)) : Set (Finset A) :=
  {E | E ∈ H ∧ ∀ S ∈ H, S ⊆ E → S = E}

/-- A hitting set contains an attribute from every edge of the family. -/
def Hits (H : Set (Finset A)) (X : Finset A) : Prop :=
  ∀ E ∈ H, ∃ a ∈ X, a ∈ E

private theorem mem_difference [Fintype A] [DecidableEq V] {t u : A → V} {a : A} :
    a ∈ difference t u ↔ t a ≠ u a :=
  ⟨fun h => (Finset.mem_filter.mp h).2,
    fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ a, h⟩⟩

private theorem difference_comm [Fintype A] [DecidableEq V] (t u : A → V) :
    difference t u = difference u t := by
  apply Finset.ext
  intro a
  exact ⟨fun h => mem_difference.mpr (Ne.symm (mem_difference.mp h)),
    fun h => mem_difference.mpr (Ne.symm (mem_difference.mp h))⟩

private theorem exists_minimal_below {H : Set (Finset A)} {E : Finset A} (hE : E ∈ H) :
    ∃ M ∈ minimalMembers H, M ⊆ E := by
  classical
  refine Finset.strongInductionOn
    (p := fun S => S ∈ H → ∃ M ∈ minimalMembers H, M ⊆ S) E ?_ hE
  intro S ih hS
  by_cases hsmall : ∃ M ∈ H, M ⊂ S
  · obtain ⟨M, hM, hMS⟩ := hsmall
    obtain ⟨N, hN, hNM⟩ := ih M hMS hM
    exact ⟨N, hN, hNM.trans (Finset.ssubset_iff_subset_ne.mp hMS).1⟩
  · refine ⟨S, ⟨hS, ?_⟩, subset_rfl⟩
    intro M hM hMS
    by_contra hne
    exact hsmall ⟨M, hM, Finset.ssubset_iff_subset_ne.mpr ⟨hMS, hne⟩⟩

private theorem hits_minimal_iff (H : Set (Finset A)) (X : Finset A) :
    Hits (minimalMembers H) X ↔ Hits H X := by
  constructor
  · intro h E hE
    obtain ⟨M, hM, hME⟩ := exists_minimal_below hE
    obtain ⟨a, haX, haM⟩ := h M hM
    exact ⟨a, haX, hME haM⟩
  · intro h E hE
    exact h E hE.1

private theorem unique_on_iff_hits [Fintype A] [DecidableEq V]
    (r : Finset (A → V)) (X : Finset A) : UniqueOn r X ↔ Hits (differenceFamily r) X := by
  constructor
  · intro h E hE
    obtain ⟨t, ht, u, hu, hne, rfl⟩ := hE
    by_contra hmiss
    apply hne
    funext a
    refine h t (Finset.mem_coe.mpr ht) u (Finset.mem_coe.mpr hu) ?_ a (Finset.mem_univ a)
    intro b hb
    by_contra hdiff
    exact hmiss ⟨b, hb, mem_difference.mpr hdiff⟩
  · intro h t ht u hu heq a _
    by_contra hne
    have htu : t ≠ u := fun e => hne (congrFun e a)
    have hE : difference t u ∈ differenceFamily r :=
      ⟨t, Finset.mem_coe.mp ht, u, Finset.mem_coe.mp hu, htu, rfl⟩
    obtain ⟨b, hb, hdiff⟩ := h _ hE
    exact (mem_difference.mp hdiff) (heq b hb)

/-- For a finite relation over a finite attribute type, the inclusion-minimal unique column
combinations are exactly the inclusion-minimal hitting sets of its inclusion-minimal
sets of differences between distinct rows.
Compare Bläsius, Friedrich and Schirneck, *The Complexity of Dependency Detection and Discovery
in Relational Databases*, arXiv:2103.13331 (2021), Observation 5. -/
theorem minimal_uniques_eq_minimal_transversals [Fintype A] [DecidableEq V]
    (r : Finset (A → V)) :
    minimalMembers {X | UniqueOn r X} =
      minimalMembers {X | Hits (minimalMembers (differenceFamily r)) X} := by
  have h : {X | UniqueOn r X} = {X | Hits (minimalMembers (differenceFamily r)) X} :=
    Set.ext fun X => (unique_on_iff_hits r X).trans (hits_minimal_iff (differenceFamily r) X).symm
  exact congrArg minimalMembers h

/-- The row associated with an edge, using the edge itself as its distinct value tag. -/
def edgeRow [DecidableEq A] (E : Finset A) (a : A) : Option (Finset A) :=
  if a ∈ E then some E else none

/-- The finite set consisting of the all-`none` row and the tagged row for each edge.
Equal rows contribute only once.
The finite-set and `Option` encoding is our own. -/
def relationOf [Fintype A] [DecidableEq A] (H : Finset (Finset A)) :
    Finset (A → Option (Finset A)) :=
  insert (fun _ => none) (H.image edgeRow)

/-- The relation realizing a family uses at most one row per edge plus its all-none row. -/
theorem card_relationOf_le [Fintype A] [DecidableEq A] (H : Finset (Finset A)) :
    (relationOf H).card ≤ H.card + 1 := by
  calc
    (relationOf H).card ≤ (H.image edgeRow).card + 1 := Finset.card_insert_le _ _
    _ ≤ H.card + 1 := Nat.add_le_add_right Finset.card_image_le 1

private theorem edge_row_of_mem [DecidableEq A] {E : Finset A} {a : A} (ha : a ∈ E) :
    edgeRow E a = some E := by
  simp only [edgeRow, ha, ↓reduceIte]

private theorem edge_row_of_notMem [DecidableEq A] {E : Finset A} {a : A} (ha : a ∉ E) :
    edgeRow E a = none := by
  simp only [edgeRow, ha, ↓reduceIte]

private theorem difference_base_edge [Fintype A] [DecidableEq A] (E : Finset A) :
    difference (fun _ : A => none) (edgeRow E) = E := by
  apply Finset.ext
  intro a
  rw [mem_difference]
  by_cases ha : a ∈ E
  · rw [edge_row_of_mem ha]
    refine ⟨fun _ => ha, fun _ he => ?_⟩
    cases he
  · rw [edge_row_of_notMem ha]
    exact ⟨fun h => (h rfl).elim, fun h => (ha h).elim⟩

private theorem base_ne_edge [DecidableEq A] {E : Finset A} (hE : E.Nonempty) :
    (fun _ : A => none) ≠ edgeRow E := by
  obtain ⟨a, ha⟩ := hE
  intro h
  have he : none = edgeRow E a := congrFun h a
  rw [edge_row_of_mem ha] at he
  cases he

private theorem edge_subset_difference [Fintype A] [DecidableEq A] {E S : Finset A}
    (hne : E ≠ S) : E ⊆ difference (edgeRow E) (edgeRow S) := by
  intro a ha
  apply mem_difference.mpr
  rw [edge_row_of_mem ha]
  by_cases hs : a ∈ S
  · rw [edge_row_of_mem hs]
    exact fun he => hne (Option.some.inj he)
  · rw [edge_row_of_notMem hs]
    intro he
    cases he

private theorem mem_difference_family_of_edge [Fintype A] [DecidableEq A]
    {H : Finset (Finset A)} {E : Finset A} (hE : E ∈ H) (hn : E.Nonempty) :
    E ∈ differenceFamily (relationOf H) :=
  ⟨fun _ => none, Finset.mem_insert_self _ _,
    edgeRow E, Finset.mem_insert_of_mem (Finset.mem_image_of_mem edgeRow hE),
    base_ne_edge hn, difference_base_edge E⟩

private theorem exists_edge_below_difference [Fintype A] [DecidableEq A]
    {H : Finset (Finset A)} {D : Finset A} (hD : D ∈ differenceFamily (relationOf H)) :
    ∃ E ∈ H, E ⊆ D := by
  obtain ⟨t, ht, u, hu, hne, rfl⟩ := hD
  change t ∈ insert (fun _ : A => none) (H.image edgeRow) at ht
  change u ∈ insert (fun _ : A => none) (H.image edgeRow) at hu
  rcases Finset.mem_insert.mp ht with ht | ht
  · subst t
    rcases Finset.mem_insert.mp hu with hu | hu
    · subst u
      exact (hne rfl).elim
    · obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp hu
      exact ⟨E, hE, Finset.subset_of_eq (difference_base_edge E).symm⟩
  · obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp ht
    refine ⟨E, hE, ?_⟩
    rcases Finset.mem_insert.mp hu with hu | hu
    · subst u
      rw [difference_comm]
      exact Finset.subset_of_eq (difference_base_edge E).symm
    · obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp hu
      exact edge_subset_difference (fun he => hne (congrArg edgeRow he))

/-- For a finite Sperner family of nonempty edges over a finite attribute type, the
inclusion-minimal differences between distinct rows of its tagged relation are exactly
that family. Compare Bläsius, Friedrich and Schirneck, *The Complexity of Dependency Detection
and Discovery in Relational Databases*, arXiv:2103.13331 (2021), proof of Lemma 6; the
statement for this `Option`-tagged finite-set encoding is derived here. -/
theorem minimal_differences_relationOf_eq [Fintype A] [DecidableEq A] (H : Finset (Finset A))
    (hNonempty : ∀ E ∈ H, E.Nonempty)
    (hSperner : ∀ E ∈ H, ∀ S ∈ H, E ⊆ S → E = S) :
    minimalMembers (differenceFamily (relationOf H)) = (H : Set (Finset A)) := by
  ext E
  constructor
  · intro hE
    obtain ⟨S, hS, hSE⟩ := exists_edge_below_difference hE.1
    have he : S = E := hE.2 S (mem_difference_family_of_edge hS (hNonempty S hS)) hSE
    exact Finset.mem_coe.mpr (he ▸ hS)
  · intro hE
    have hEH := Finset.mem_coe.mp hE
    refine ⟨mem_difference_family_of_edge hEH (hNonempty E hEH), ?_⟩
    intro S hS hSE
    obtain ⟨F, hF, hFS⟩ := exists_edge_below_difference hS
    have he : F = E := hSperner F hF E hEH (hFS.trans hSE)
    rw [he] at hFS
    exact Finset.Subset.antisymm hSE hFS

end Cslib.Databases.UniqueColumnCombinations
