/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.FunctorFamily.ArrowFailureSupport

/-!
# Logical operations on properties of arrow diagrams

Let \(\Phi_i:C\to\operatorname{Arr}(D)\) be a family of arrow diagrams.
Failure of a conjunction is the union of the failure supports. Failure of a
disjunction requires a common object witness, so it is only contained in the
intersection in general. Quantifying over properties gives the corresponding
union and intersection statements.

When all objects of \(C\) are isomorphic, an isomorphism-invariant property
can transport its witness to another object. This supplies the common witness
needed for stronger disjunction statements. The empty-source cases are retained.

Source: derived here.
-/

@[expose] public noncomputable section

universe uI uK uC vC uD vD

namespace CategoryTheory.FunctorFamily

variable {I : Type uI} {K : Type uK}
  {C : Type uC} [Category.{vC} C]
  {D : Type uD} [Category.{vD} D]

/-- **Failure of a conjunction.** For properties \(P,Q\) on morphisms in \(D\)
and any family \(\Phi_i:C\to\operatorname{Arr}(D)\), the failure support of
\(P\land Q\) is the union of the two separate failure supports.

Source: derived here. -/
theorem arrowFailureSupport_and (P Q : MorphismProperty D)
    (Φ : I → (C ⥤ Arrow D)) :
    arrowFailureSupport (fun {X Y} (f : X ⟶ Y) => P f ∧ Q f) Φ =
      arrowFailureSupport P Φ ∪ arrowFailureSupport Q Φ := by
  classical
  apply Set.ext
  intro i
  constructor
  · rintro ⟨X, hX⟩
    by_cases hP : P ((Φ i).obj X).hom
    · exact Or.inr ⟨X, fun hQ => hX ⟨hP, hQ⟩⟩
    · exact Or.inl ⟨X, hP⟩
  · rintro (⟨X, hX⟩ | ⟨X, hX⟩)
    · exact ⟨X, fun h => hX h.1⟩
    · exact ⟨X, fun h => hX h.2⟩

/-- **A common witness for failure of a disjunction.** An index fails
\(P\lor Q\) exactly when one object of \(C\) gives a morphism failing both
properties. Separate witnesses for \(P\) and \(Q\) do not suffice.

Source: derived here. -/
theorem mem_arrowFailureSupport_or_iff (P Q : MorphismProperty D)
    (Φ : I → (C ⥤ Arrow D)) (i : I) :
    i ∈ arrowFailureSupport (fun {X Y} (f : X ⟶ Y) => P f ∨ Q f) Φ ↔
      ∃ X : C, ¬ P ((Φ i).obj X).hom ∧ ¬ Q ((Φ i).obj X).hom := by
  constructor
  · rintro ⟨X, hX⟩
    exact ⟨X, ⟨fun hP => hX (Or.inl hP), fun hQ => hX (Or.inr hQ)⟩⟩
  · rintro ⟨X, hP, hQ⟩
    exact ⟨X, fun h => h.elim hP hQ⟩

/-- **Failures of a disjunction lie in both failure supports.** This inclusion
holds in arbitrary source and target categories. Equality can fail when the
separate failure witnesses are different objects.

Source: derived here. -/
theorem arrowFailureSupport_or_subset (P Q : MorphismProperty D)
    (Φ : I → (C ⥤ Arrow D)) :
    arrowFailureSupport (fun {X Y} (f : X ⟶ Y) => P f ∨ Q f) Φ ⊆
      arrowFailureSupport P Φ ∩ arrowFailureSupport Q Φ := by
  rintro i ⟨X, hX⟩
  exact ⟨⟨X, fun hP => hX (Or.inl hP)⟩,
    ⟨X, fun hQ => hX (Or.inr hQ)⟩⟩

/-- **Disjunction for a source with one isomorphism class.** Suppose every two
objects of \(C\) are isomorphic and \(Q\) is invariant under arrow isomorphisms
in \(D\). Then a failure witness for \(Q\) can be moved to a witness for \(P\),
and failure of \(P\lor Q\) is the intersection of the failure supports.
The property \(P\) itself need not be invariant under isomorphisms.

Source: derived here. -/
theorem arrowFailureSupport_or_of_objects_iso (P Q : MorphismProperty D)
    [Q.RespectsIso] (Φ : I → (C ⥤ Arrow D))
    (hC : ∀ X Y : C, Nonempty (X ≅ Y)) :
    arrowFailureSupport (fun {X Y} (f : X ⟶ Y) => P f ∨ Q f) Φ =
      arrowFailureSupport P Φ ∩ arrowFailureSupport Q Φ := by
  apply Set.ext
  intro i
  constructor
  · exact arrowFailureSupport_or_subset P Q Φ
  · rintro ⟨⟨X, hP⟩, ⟨Y, hQ⟩⟩
    obtain ⟨e⟩ := hC X Y
    have he : Q ((Φ i).obj X).hom ↔ Q ((Φ i).obj Y).hom :=
      Q.arrow_iso_iff ((Φ i).mapIso e)
    exact ⟨X, fun h => h.elim hP (fun hQX => hQ (he.mp hQX))⟩

/-- **Failure of a universally quantified property.** For properties \(P_k\)
indexed by any type \(K\), failure of \(\forall k, P_k\) has support
\(\bigcup_k\operatorname{Fail}_{P_k}(\Phi)\). This includes an empty type \(K\).

Source: derived here. -/
theorem arrowFailureSupport_forall (P : K → MorphismProperty D)
    (Φ : I → (C ⥤ Arrow D)) :
    arrowFailureSupport (fun {X Y} (f : X ⟶ Y) => ∀ k : K, P k f) Φ =
      ⋃ k : K, arrowFailureSupport (P k) Φ := by
  classical
  apply Set.ext
  intro i
  constructor
  · rintro ⟨X, hX⟩
    by_contra hi
    apply hX
    intro k
    by_contra hk
    exact hi (Set.mem_iUnion.mpr ⟨k, ⟨X, hk⟩⟩)
  · intro hi
    rcases Set.mem_iUnion.mp hi with ⟨k, ⟨X, hX⟩⟩
    exact ⟨X, fun h => hX (h k)⟩

/-- **A common witness for failure of an existential property.** Failure of
\(\exists k,P_k\) at an index means that one morphism of its diagram fails
all properties \(P_k\). The same object must witness every failure.

Source: derived here. -/
theorem mem_arrowFailureSupport_exists_iff (P : K → MorphismProperty D)
    (Φ : I → (C ⥤ Arrow D)) (i : I) :
    i ∈ arrowFailureSupport (fun {X Y} (f : X ⟶ Y) => ∃ k : K, P k f) Φ ↔
      ∃ X : C, ∀ k : K, ¬ P k ((Φ i).obj X).hom := by
  constructor
  · rintro ⟨X, hX⟩
    exact ⟨X, fun k hk => hX ⟨k, hk⟩⟩
  · rintro ⟨X, hX⟩
    exact ⟨X, fun h => h.elim (fun k hk => hX k hk)⟩

/-- **Failure of an existential property lies in every failure support.** For
arbitrary categories and any index type \(K\), the failure support of
\(\exists k,P_k\) lies in \(\bigcap_k\operatorname{Fail}_{P_k}(\Phi)\).
Separate witnesses in the intersection need not give a common witness.

Source: derived here. -/
theorem arrowFailureSupport_exists_subset (P : K → MorphismProperty D)
    (Φ : I → (C ⥤ Arrow D)) :
    arrowFailureSupport (fun {X Y} (f : X ⟶ Y) => ∃ k : K, P k f) Φ ⊆
      ⋂ k : K, arrowFailureSupport (P k) Φ := by
  rintro i ⟨X, hX⟩
  exact Set.mem_iInter.mpr (fun k => ⟨X, fun hk => hX ⟨k, hk⟩⟩)

/-- **Existential properties for a nonempty source with one isomorphism class.**
Suppose \(C\) is nonempty, all its objects are isomorphic, and every \(P_k\)
is invariant under arrow isomorphisms. All failure witnesses can then be moved
to a fixed object, giving equality with the intersection of failure supports.
The property-indexing type \(K\) may be empty.

Source: derived here. -/
theorem arrowFailureSupport_exists_of_objects_iso [Nonempty C]
    (P : K → MorphismProperty D) [∀ k : K, (P k).RespectsIso]
    (Φ : I → (C ⥤ Arrow D)) (hC : ∀ X Y : C, Nonempty (X ≅ Y)) :
    arrowFailureSupport (fun {X Y} (f : X ⟶ Y) => ∃ k : K, P k f) Φ =
      ⋂ k : K, arrowFailureSupport (P k) Φ := by
  classical
  apply Set.ext
  intro i
  constructor
  · exact arrowFailureSupport_exists_subset P Φ
  · intro hi
    let X : C := Classical.choice (inferInstance : Nonempty C)
    refine ⟨X, ?_⟩
    rintro ⟨k, hk⟩
    obtain ⟨Y, hY⟩ := Set.mem_iInter.mp hi k
    obtain ⟨e⟩ := hC X Y
    have he : P k ((Φ i).obj X).hom ↔ P k ((Φ i).obj Y).hom :=
      (P k).arrow_iso_iff ((Φ i).mapIso e)
    exact hY (he.mp hk)

/-- **The always true property has no failures.** This statement applies to
any family of arrow diagrams, including empty source and index types.

Source: derived here. -/
theorem arrowFailureSupport_true (Φ : I → (C ⥤ Arrow D)) :
    arrowFailureSupport (fun {X Y} (_ : X ⟶ Y) => True) Φ = ∅ :=
  (arrowFailureSupport_eq_empty_iff _ Φ).mpr (fun _ _ => True.intro)

/-- **Failure of the always false property detects a source object.** For any
index, this property fails exactly when the source category is nonempty.
This isolates the empty-source case without adding an inhabitant assumption.

Source: derived here. -/
theorem mem_arrowFailureSupport_false_iff (Φ : I → (C ⥤ Arrow D)) (i : I) :
    i ∈ arrowFailureSupport (fun {X Y} (_ : X ⟶ Y) => False) Φ ↔ Nonempty C := by
  constructor
  · rintro ⟨X, _⟩
    exact ⟨X⟩
  · rintro ⟨X⟩
    exact ⟨X, not_false⟩

/-- **Every index fails the always false property for a nonempty source.**
For a nonempty category \(C\), the failure support is the entire index type.
The arrow diagrams may be arbitrary.

Source: derived here. -/
theorem arrowFailureSupport_false [Nonempty C] (Φ : I → (C ⥤ Arrow D)) :
    arrowFailureSupport (fun {X Y} (_ : X ⟶ Y) => False) Φ = Set.univ := by
  apply Set.ext
  intro i
  constructor
  · intro _
    trivial
  · intro _
    exact (mem_arrowFailureSupport_false_iff Φ i).mpr inferInstance

end CategoryTheory.FunctorFamily
