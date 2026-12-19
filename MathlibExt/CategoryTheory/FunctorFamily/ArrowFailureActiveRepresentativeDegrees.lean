/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.FunctorFamily.ArrowFailureObjectProfiles

/-!
# Exact failure degrees with inactive source objects

Let \(\Phi_n:C\to\operatorname{Arr}(D)\) be arrow diagrams and \(P\) a
morphism property invariant under arrow isomorphisms. A finite list contains
active representatives with actual individual last failure degrees. Every
other source object either has no failures or is isomorphic to an active
representative. Individual bounds aggregate by an explicit finite maximum.

For a nonempty active list the maximum is attained by an actual representative,
whose boundary failure supplies the global exact degree. An empty active list
gives empty global support and no exact degree, including zero. The optional
degree distinguishes this case from an actual last failure at degree zero.

Source: derived here.
-/

@[expose] public noncomputable section

universe uC vC uD vD

namespace CategoryTheory.FunctorFamily.ArrowFailure

variable {C : Type uC} [Category.{vC} C]
  {D : Type uD} [Category.{vD} D]

private theorem active_le_foldr_max (d : C → ℕ) :
    ∀ xs : List C, ∀ X : C, X ∈ xs →
      d X ≤ xs.foldr (fun Y n => max (d Y) n) 0 := by
  intro xs
  induction xs with
  | nil =>
    intro X hX
    cases hX
  | cons Y ys ih =>
    intro X hX
    change d X ≤ max (d Y) (ys.foldr (fun Z n => max (d Z) n) 0)
    simp only [List.mem_cons] at hX
    rcases hX with rfl | hX
    · exact le_max_left _ _
    · exact le_trans (ih X hX) (le_max_right _ _)

private theorem active_exists_eq_foldr_max (d : C → ℕ) :
    ∀ xs : List C, xs ≠ [] → ∃ Y : C, Y ∈ xs ∧
      d Y = xs.foldr (fun Z n => max (d Z) n) 0 := by
  intro xs
  induction xs with
  | nil =>
    intro h
    exact False.elim (h rfl)
  | cons Y ys ih =>
    intro _
    by_cases hys : ys = []
    · subst ys
      refine ⟨Y, by simp, ?_⟩
      change d Y = max (d Y) 0
      exact (max_eq_left (Nat.zero_le (d Y))).symm
    · obtain ⟨Z, hZ, hmax⟩ := ih hys
      by_cases hYZ : d Y ≤ d Z
      · refine ⟨Z, ?_, ?_⟩
        · simp only [List.mem_cons]
          exact Or.inr hZ
        · change d Z = max (d Y) (ys.foldr (fun W n => max (d W) n) 0)
          rw [← hmax, max_eq_right hYZ]
      · refine ⟨Y, by simp, ?_⟩
        change d Y = max (d Y) (ys.foldr (fun W n => max (d W) n) 0)
        rw [← hmax, max_eq_left (Nat.le_of_lt (Nat.lt_of_not_ge hYZ))]

/-- **An optional degree from active representatives.** For a finite list
\(S\) of active objects with individual degree function \(d_Y\), this is
None when \(S\) is empty and Some of the explicit foldr maximum otherwise.
None records the absence of failures; Some zero records an actual zero failure.

Source: derived here. -/
def activeRepresentativeDegree (d : C → ℕ) : List C → Option ℕ
  | [] => none
  | X :: xs => some ((X :: xs).foldr (fun Y n => max (d Y) n) 0)

/-- **The explicit maximum bounds active and inactive objects.** Let
\(\Phi_n:C\to\operatorname{Arr}(D)\) be arrow diagrams and \(P\) invariant
under arrow isomorphisms. Suppose every source object has empty objectwise
support or is isomorphic to an element of a finite list \(S\). If each listed
object has its individual bound \(d_Y\), the explicit maximum over \(S\),
with initial value zero, is a uniform bound on every source object.

Source: derived here. -/
theorem holdsAbove_foldr_max_with_inactive_objects
    (P : MorphismProperty D) [P.RespectsIso] (Φ : ℕ → (C ⥤ Arrow D))
    (xs : List C) (d : C → ℕ)
    (hcover : ∀ X : C, objectSupport P Φ X = ∅ ∨
      ∃ Y : C, Y ∈ xs ∧ Nonempty (Y ≅ X))
    (hbound : ∀ Y : C, Y ∈ xs → HoldsAboveAt P Φ Y (d Y)) :
    HoldsAbove P Φ (xs.foldr (fun Y n => max (d Y) n) 0) := by
  intro n hn X
  rcases hcover X with hzero | ⟨Y, hY, ⟨e⟩⟩
  · exact (objectSupport_eq_empty_iff P Φ X).mp hzero n
  · have hle : d Y ≤ xs.foldr (fun Z k => max (d Z) k) 0 :=
      active_le_foldr_max d xs Y hY
    exact (P.arrow_iso_iff ((Φ n).mapIso e)).mp
      (hbound Y hY n (lt_of_le_of_lt hle hn))

/-- **A nonempty active list gives an attained global exact degree.** Let
\(\Phi_n:C\to\operatorname{Arr}(D)\) be arrow diagrams and \(P\) invariant
under arrow isomorphisms. Suppose every object has no failures or is isomorphic
to an active representative, each active representative has actual individual
degree \(d_Y\), and the active list is nonempty. Its explicit maximum is the
global exact degree, with an actual boundary witness attaining that maximum.

Source: derived here. -/
theorem hasDimension_foldr_max_with_inactive_objects
    (P : MorphismProperty D) [P.RespectsIso] (Φ : ℕ → (C ⥤ Arrow D))
    (xs : List C) (d : C → ℕ) (hne : xs ≠ [])
    (hcover : ∀ X : C, objectSupport P Φ X = ∅ ∨
      ∃ Y : C, Y ∈ xs ∧ Nonempty (Y ≅ X))
    (hlocal : ∀ Y : C, Y ∈ xs → HasDimensionAt P Φ Y (d Y)) :
    HasDimension P Φ (xs.foldr (fun Y n => max (d Y) n) 0) := by
  refine ⟨holdsAbove_foldr_max_with_inactive_objects P Φ xs d hcover
    (fun Y hY => (hlocal Y hY).1), ?_⟩
  obtain ⟨Y, hY, hmax⟩ := active_exists_eq_foldr_max d xs hne
  change ∃ X : C, ¬ P ((Φ (xs.foldr (fun Z n => max (d Z) n) 0)).obj X).hom
  refine ⟨Y, ?_⟩
  rw [← hmax]
  exact (hlocal Y hY).2

/-- **An empty active list gives empty support.** For arrow diagrams and
property \(P\), suppose every source object has no failures or is isomorphic
to an element of a finite active list. If that list is empty, every object has
empty objectwise support and the global failure support is empty.

Source: derived here. -/
theorem support_eq_empty_of_empty_active_list
    (P : MorphismProperty D) (Φ : ℕ → (C ⥤ Arrow D))
    (xs : List C) (hxs : xs = [])
    (hcover : ∀ X : C, objectSupport P Φ X = ∅ ∨
      ∃ Y : C, Y ∈ xs ∧ Nonempty (Y ≅ X)) :
    arrowFailureSupport P Φ = ∅ := by
  apply (arrowFailureSupport_eq_empty_iff P Φ).mpr
  intro n X
  rcases hcover X with hzero | ⟨Y, hY, _⟩
  · exact (objectSupport_eq_empty_iff P Φ X).mp hzero n
  · rw [hxs] at hY
    cases hY

/-- **The optional active maximum realizes the complete global profile.**
Let \(\Phi_n:C\to\operatorname{Arr}(D)\) be arrow diagrams and \(P\) invariant
under arrow isomorphisms. Suppose each listed active representative has actual
individual degree \(d_Y\), and every other object has no failures or is
isomorphic to a listed representative. None yields empty support; Some \(e\)
yields actual global exact degree \(e\). No global bound or maximum witness
is assumed: both are constructed from the local data.

Source: derived here. -/
theorem activeRepresentativeDegree_realizes_profile
    (P : MorphismProperty D) [P.RespectsIso] (Φ : ℕ → (C ⥤ Arrow D))
    (xs : List C) (d : C → ℕ)
    (hcover : ∀ X : C, objectSupport P Φ X = ∅ ∨
      ∃ Y : C, Y ∈ xs ∧ Nonempty (Y ≅ X))
    (hlocal : ∀ Y : C, Y ∈ xs → HasDimensionAt P Φ Y (d Y)) :
    match activeRepresentativeDegree d xs with
    | none => arrowFailureSupport P Φ = ∅
    | some e => HasDimension P Φ e := by
  cases xs with
  | nil => exact support_eq_empty_of_empty_active_list P Φ [] rfl hcover
  | cons X xs =>
    exact hasDimension_foldr_max_with_inactive_objects P Φ (X :: xs) d
      (by simp) hcover hlocal

/-- **None is equivalent to no global failures.** Under the active-list
hypotheses for arrow diagrams and an invariant property \(P\), the optional
maximum is None exactly when the global support is empty. Some zero cannot
occur for an empty support, because it has an actual boundary witness.

Source: derived here. -/
theorem activeRepresentativeDegree_eq_none_iff
    (P : MorphismProperty D) [P.RespectsIso] (Φ : ℕ → (C ⥤ Arrow D))
    (xs : List C) (d : C → ℕ)
    (hcover : ∀ X : C, objectSupport P Φ X = ∅ ∨
      ∃ Y : C, Y ∈ xs ∧ Nonempty (Y ≅ X))
    (hlocal : ∀ Y : C, Y ∈ xs → HasDimensionAt P Φ Y (d Y)) :
    activeRepresentativeDegree d xs = none ↔ arrowFailureSupport P Φ = ∅ := by
  have hprofile := activeRepresentativeDegree_realizes_profile P Φ xs d hcover hlocal
  cases hdegree : activeRepresentativeDegree d xs with
  | none =>
    rw [hdegree] at hprofile
    exact ⟨fun _ => hprofile, fun _ => rfl⟩
  | some e =>
    rw [hdegree] at hprofile
    constructor
    · intro h
      cases h
    · intro hzero
      have hmem := hprofile.2
      rw [hzero] at hmem
      exact False.elim hmem

/-- **Some of a degree is equivalent to that actual global exact degree.**
Under the active-list hypotheses for arrow diagrams and an invariant property,
the optional maximum is Some \(e\) exactly when \(e\) is the global exact
failure degree. The None case gives no exact degree, including zero.

Source: derived here. -/
theorem activeRepresentativeDegree_eq_some_iff
    (P : MorphismProperty D) [P.RespectsIso] (Φ : ℕ → (C ⥤ Arrow D))
    (xs : List C) (d : C → ℕ)
    (hcover : ∀ X : C, objectSupport P Φ X = ∅ ∨
      ∃ Y : C, Y ∈ xs ∧ Nonempty (Y ≅ X))
    (hlocal : ∀ Y : C, Y ∈ xs → HasDimensionAt P Φ Y (d Y)) (e : ℕ) :
    activeRepresentativeDegree d xs = some e ↔ HasDimension P Φ e := by
  have hprofile := activeRepresentativeDegree_realizes_profile P Φ xs d hcover hlocal
  cases hdegree : activeRepresentativeDegree d xs with
  | none =>
    rw [hdegree] at hprofile
    constructor
    · intro h
      cases h
    · intro he
      have hmem := he.2
      rw [hprofile] at hmem
      exact False.elim hmem
  | some a =>
    rw [hdegree] at hprofile
    constructor
    · intro h
      cases h
      exact hprofile
    · intro he
      have ha : a = e := hprofile.unique he
      rw [ha]

end CategoryTheory.FunctorFamily.ArrowFailure
