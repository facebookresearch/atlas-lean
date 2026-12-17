/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.FunctorFamily.ArrowFailureDegree

/-!
# Objectwise and global failure profiles of arrow diagrams

Let \(\Phi_n:C\to\operatorname{Arr}(D)\) be arrow diagrams and \(P\) a morphism
property on \(D\). Each source object has its own failure support and eventual
property bounds. Global support is their union; a global uniform bound requires
the same bound at every object. A global exact degree requires both that uniform
bound and an object with an actual failure at the boundary.

An object with no failures has empty support and no exact failure degree,
including degree zero. Source-object isomorphisms preserve these profiles for
an arrow-isomorphism-invariant property.

Source: derived here.
-/

@[expose] public noncomputable section

universe uI uC vC uD vD

namespace CategoryTheory.FunctorFamily.ArrowFailure

variable {I : Type uI} {C : Type uC} [Category.{vC} C]
  {D : Type uD} [Category.{vD} D]

/-- **Failure support at an actual source object.** For arrow diagrams
\(\Phi_i:C\to\operatorname{Arr}(D)\) and a morphism property \(P\), the support
at \(X\) is \(\{i\mid\neg P(\Phi_i(X))\}\). No other source object supplies
a witness for this objectwise support.

Source: derived here. -/
def objectSupport (P : MorphismProperty D) (Φ : I → (C ⥤ Arrow D)) (X : C) : Set I :=
  {i | ¬ P ((Φ i).obj X).hom}

/-- **Global support is the union of objectwise supports.** For categories
\(C,D\), arrow diagrams \(\Phi_i:C\to\operatorname{Arr}(D)\), and any morphism
property \(P\), an actual object witnesses each global failure. Thus global
failure support equals \(\bigcup_{X\in C}\operatorname{Fail}_{P,X}(\Phi)\).

Source: derived here. -/
theorem support_eq_iUnion_objectSupport (P : MorphismProperty D)
    (Φ : I → (C ⥤ Arrow D)) :
    arrowFailureSupport P Φ = ⋃ X : C, objectSupport P Φ X := by
  apply Set.ext
  intro i
  constructor
  · rintro ⟨X, hX⟩
    exact Set.mem_iUnion.mpr ⟨X, hX⟩
  · intro hi
    obtain ⟨X, hX⟩ := Set.mem_iUnion.mp hi
    exact ⟨X, hX⟩

/-- **No objectwise failure means every map there has the property.** For
arrow diagrams \(\Phi_i\), a morphism property \(P\), and \(X\in C\), objectwise
support is empty exactly when every \(\Phi_i(X)\) has \(P\). This includes an
empty index type.

Source: derived here. -/
theorem objectSupport_eq_empty_iff (P : MorphismProperty D)
    (Φ : I → (C ⥤ Arrow D)) (X : C) :
    objectSupport P Φ X = ∅ ↔ ∀ i : I, P ((Φ i).obj X).hom := by
  classical
  constructor
  · intro h i
    by_contra hi
    have hmem : i ∈ objectSupport P Φ X := hi
    rw [h] at hmem
    exact hmem
  · intro h
    apply Set.ext
    intro i
    constructor
    · intro hi
      exact False.elim (hi (h i))
    · intro hi
      exact False.elim hi

/-- **Isomorphic source objects have the same objectwise support.** Let
\(\Phi_i:C\to\operatorname{Arr}(D)\) be arrow diagrams and \(P\) invariant
under arrow isomorphisms. A source isomorphism \(X\cong Y\) maps to an actual
arrow isomorphism at every index and identifies the two objectwise failure sets.

Source: derived here. -/
theorem objectSupport_iso (P : MorphismProperty D) [P.RespectsIso]
    (Φ : I → (C ⥤ Arrow D)) {X Y : C} (e : X ≅ Y) :
    objectSupport P Φ X = objectSupport P Φ Y := by
  apply Set.ext
  intro i
  constructor
  · intro hX
    intro hY
    exact hX ((P.arrow_iso_iff ((Φ i).mapIso e)).mpr hY)
  · intro hY
    intro hX
    exact hY ((P.arrow_iso_iff ((Φ i).mapIso e)).mp hX)

/-- **An individual eventual bound.** For natural-number arrow diagrams
\(\Phi_n:C\to\operatorname{Arr}(D)\), this asserts \(P(\Phi_n(X))\) for every
\(n>d\) at the fixed object \(X\). It does not require the bound at other objects.

Source: derived here. -/
def HoldsAboveAt (P : MorphismProperty D) (Φ : ℕ → (C ⥤ Arrow D))
    (X : C) (d : ℕ) : Prop :=
  ∀ n : ℕ, d < n → P ((Φ n).obj X).hom

/-- **An actual individual last failure.** For arrow diagrams \(\Phi_n\),
property \(P\), and \(X\in C\), this is an individual bound at \(d\) together
with a failure of \(P\) at \(\Phi_d(X)\). An object with no failures does not
receive an exact degree zero.

Source: derived here. -/
def HasDimensionAt (P : MorphismProperty D) (Φ : ℕ → (C ⥤ Arrow D))
    (X : C) (d : ℕ) : Prop :=
  HoldsAboveAt P Φ X d ∧ d ∈ objectSupport P Φ X

/-- **A uniform bound is a common individual bound.** For any categories
\(C,D\), arrow diagrams \(\Phi_n\), and morphism property \(P\), the global
bound at \(d\) holds exactly when every object has its individual bound at the
same \(d\). Individual bounds with different degrees need not be uniform.

Source: derived here. -/
theorem holdsAbove_iff_forall_at (P : MorphismProperty D)
    (Φ : ℕ → (C ⥤ Arrow D)) (d : ℕ) :
    HoldsAbove P Φ d ↔ ∀ X : C, HoldsAboveAt P Φ X d := by
  constructor
  · intro h X n hn
    exact h n hn X
  · intro h n hn X
    exact h X n hn

/-- **A global exact degree retains an individual actual last failure.** For
arrow diagrams \(\Phi_n:C\to\operatorname{Arr}(D)\) and property \(P\), global
exact degree \(d\) is equivalent to a uniform bound at \(d\) and an object with
individual exact degree \(d\). The uniform hypothesis is essential.

Source: derived here. -/
theorem hasDimension_iff_uniform_and_exists_at (P : MorphismProperty D)
    (Φ : ℕ → (C ⥤ Arrow D)) (d : ℕ) :
    HasDimension P Φ d ↔ HoldsAbove P Φ d ∧ ∃ X : C, HasDimensionAt P Φ X d := by
  constructor
  · rintro ⟨h, ⟨X, hX⟩⟩
    exact ⟨h, X, ⟨fun n hn => h n hn X, hX⟩⟩
  · rintro ⟨h, X, hX⟩
    exact ⟨h, X, hX.2⟩

/-- **An object with empty support has no exact degree.** For arrow diagrams
and property \(P\), empty objectwise support at \(X\) gives no individual last
failure at any degree, including zero.

Source: derived here. -/
theorem not_hasDimensionAt_of_objectSupport_eq_empty (P : MorphismProperty D)
    (Φ : ℕ → (C ⥤ Arrow D)) (X : C) (h : objectSupport P Φ X = ∅) (d : ℕ) :
    ¬ HasDimensionAt P Φ X d := by
  rintro ⟨_, hmem⟩
  rw [h] at hmem
  exact hmem

/-- **Individual bounds are invariant under source isomorphism.** Let
\(\Phi_n:C\to\operatorname{Arr}(D)\) be arrow diagrams and \(P\) invariant
under arrow isomorphisms. For \(X\cong Y\), their individual bounds at every
\(d\) agree, using the actual mapped source isomorphism at every degree.

Source: derived here. -/
theorem holdsAboveAt_iso_iff (P : MorphismProperty D) [P.RespectsIso]
    (Φ : ℕ → (C ⥤ Arrow D)) {X Y : C} (e : X ≅ Y) (d : ℕ) :
    HoldsAboveAt P Φ X d ↔ HoldsAboveAt P Φ Y d := by
  constructor
  · intro h n hn
    exact (P.arrow_iso_iff ((Φ n).mapIso e)).mp (h n hn)
  · intro h n hn
    exact (P.arrow_iso_iff ((Φ n).mapIso e)).mpr (h n hn)

/-- **Individual exact degrees are invariant under source isomorphism.** For
arrow diagrams \(\Phi_n\), an arrow-isomorphism-invariant property \(P\), and
\(X\cong Y\), the individual exact degree at \(d\) agrees at both objects.
Both the bound and the actual boundary failure are retained.

Source: derived here. -/
theorem hasDimensionAt_iso_iff (P : MorphismProperty D) [P.RespectsIso]
    (Φ : ℕ → (C ⥤ Arrow D)) {X Y : C} (e : X ≅ Y) (d : ℕ) :
    HasDimensionAt P Φ X d ↔ HasDimensionAt P Φ Y d := by
  change (HoldsAboveAt P Φ X d ∧ d ∈ objectSupport P Φ X) ↔
    (HoldsAboveAt P Φ Y d ∧ d ∈ objectSupport P Φ Y)
  rw [holdsAboveAt_iso_iff P Φ e d, objectSupport_iso P Φ e]

/-- **A uniform bound bounds each actual individual degree.** For arrow
diagrams and property \(P\), an individual exact degree \(d\) at \(X\) lies
below every global uniform bound \(e\). The actual local failure supplies the
obstruction to any smaller uniform bound.

Source: derived here. -/
theorem HasDimensionAt.le_of_holdsAbove {P : MorphismProperty D}
    {Φ : ℕ → (C ⥤ Arrow D)} {X : C} {d e : ℕ}
    (hd : HasDimensionAt P Φ X d) (he : HoldsAbove P Φ e) : d ≤ e := by
  by_contra hde
  exact hd.2 (he d (Nat.lt_of_not_ge hde) X)

/-- **Uniqueness of an actual individual last failure.** For a fixed object
\(X\), property \(P\), and arrow-diagram family, two individual exact failure
degrees are equal. An empty object support supplies neither degree.

Source: derived here. -/
theorem HasDimensionAt.unique {P : MorphismProperty D}
    {Φ : ℕ → (C ⥤ Arrow D)} {X : C} {d e : ℕ}
    (hd : HasDimensionAt P Φ X d) (he : HasDimensionAt P Φ X e) : d = e := by
  apply Nat.le_antisymm
  · by_contra hde
    exact hd.2 (he.1 d (Nat.lt_of_not_ge hde))
  · by_contra hed
    exact he.2 (hd.1 e (Nat.lt_of_not_ge hed))

end CategoryTheory.FunctorFamily.ArrowFailure
