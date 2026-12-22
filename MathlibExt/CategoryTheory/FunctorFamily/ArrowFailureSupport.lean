/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.MorphismProperty.Basic

/-!
# Failure support of families of arrow diagrams

Let \(I\) be an index type and let \(C\) and \(D\) be categories. An indexed
family \(\Phi_i:C\to\operatorname{Arr}(D)\) records complete diagrams of
morphisms, including their commutative squares. For a property \(P\) of
morphisms in \(D\), its failure support consists of indices at which some
object of \(C\) gives a morphism without property \(P\).

The support transports through isomorphisms of arrow diagrams. Reindexing
pulls it back as a set, and restriction along a functor can remove witnesses.
No additive structure, zero objects or abelian hypotheses are required.

Source: derived here.
-/

@[expose] public noncomputable section

universe uI uJ uC vC uC' vC' uD vD

namespace CategoryTheory.FunctorFamily

variable {I : Type uI} {J : Type uJ}
  {C : Type uC} [Category.{vC} C]
  {C' : Type uC'} [Category.{vC'} C']
  {D : Type uD} [Category.{vD} D]

/-- **Failure support.** For categories \(C,D\), an index type \(I\), a morphism
property \(P\) on \(D\), and arrow diagrams \(\Phi_i:C\to\operatorname{Arr}(D)\),
this is \(\{i\mid\exists X\in C,\ \neg P(\Phi_i(X))\}\).

Source: derived here. -/
def arrowFailureSupport (P : MorphismProperty D) (Φ : I → (C ⥤ Arrow D)) : Set I :=
  {i | ∃ X : C, ¬ P ((Φ i).obj X).hom}

/-- **An actual failure witness.** An index lies in the failure support exactly
when a morphism at an object of the source category fails the given property.
The source and target categories and the index type have independent universes.

Source: derived here. -/
@[simp]
theorem mem_arrowFailureSupport_iff (P : MorphismProperty D)
    (Φ : I → (C ⥤ Arrow D)) (i : I) :
    i ∈ arrowFailureSupport P Φ ↔ ∃ X : C, ¬ P ((Φ i).obj X).hom :=
  Iff.rfl

/-- **Absence of failure at one index.** For a family of arrow diagrams and a
morphism property \(P\), an index is outside the failure support exactly when
all morphisms of its diagram have property \(P\).

Source: derived here. -/
theorem not_mem_arrowFailureSupport_iff (P : MorphismProperty D)
    (Φ : I → (C ⥤ Arrow D)) (i : I) :
    i ∉ arrowFailureSupport P Φ ↔ ∀ X : C, P ((Φ i).obj X).hom := by
  classical
  simp [arrowFailureSupport]

/-- **An empty failure support.** For arbitrary categories \(C,D\), the failure
support is empty exactly when every morphism at every index has the property.
This also covers an empty source category or an empty index type.

Source: derived here. -/
theorem arrowFailureSupport_eq_empty_iff (P : MorphismProperty D)
    (Φ : I → (C ⥤ Arrow D)) :
    arrowFailureSupport P Φ = ∅ ↔ ∀ i : I, ∀ X : C, P ((Φ i).obj X).hom := by
  constructor
  · intro h i X
    have hi : i ∉ arrowFailureSupport P Φ := by
      rw [h]
      simp
    exact (not_mem_arrowFailureSupport_iff P Φ i).mp hi X
  · intro h
    apply Set.ext
    intro i
    constructor
    · rintro ⟨X, hX⟩
      exact False.elim (hX (h i X))
    · intro hi
      exact False.elim hi

/-- **Equivalent properties have the same failures.** If properties \(P,Q\)
are equivalent on every morphism of \(D\), their failure supports agree for any
indexed family of arrow diagrams in \(D\).

Source: derived here. -/
theorem arrowFailureSupport_congr_property (P Q : MorphismProperty D)
    (Φ : I → (C ⥤ Arrow D))
    (hPQ : ∀ {X Y : D} (f : X ⟶ Y), P f ↔ Q f) :
    arrowFailureSupport P Φ = arrowFailureSupport Q Φ := by
  apply Set.ext
  intro i
  constructor
  · rintro ⟨X, hX⟩
    exact ⟨X, fun hQ => hX ((hPQ ((Φ i).obj X).hom).mpr hQ)⟩
  · rintro ⟨X, hX⟩
    exact ⟨X, fun hP => hX ((hPQ ((Φ i).obj X).hom).mp hP)⟩

/-- **A stronger property has more failures.** If \(P(f)\) implies \(Q(f)\)
for every morphism of \(D\), the failures of \(Q\) lie among the failures of
\(P\). No invariance under isomorphisms is needed for this comparison.

Source: derived here. -/
theorem arrowFailureSupport_subset_of_property_imp (P Q : MorphismProperty D)
    (Φ : I → (C ⥤ Arrow D))
    (hPQ : ∀ {X Y : D} (f : X ⟶ Y), P f → Q f) :
    arrowFailureSupport Q Φ ⊆ arrowFailureSupport P Φ := by
  rintro i ⟨X, hX⟩
  exact ⟨X, fun hP => hX (hPQ ((Φ i).obj X).hom hP)⟩

/-- **Isomorphic arrows have the same failure support.** Suppose \(P\) is
invariant under isomorphisms in \(\operatorname{Arr}(D)\). Pointwise arrow
isomorphisms between two indexed diagram families identify their failure sets.
The endpoint isomorphisms and their commutative squares are part of the data.

Source: derived here. -/
theorem arrowFailureSupport_congr_iso (P : MorphismProperty D) [P.RespectsIso]
    (Φ Ψ : I → (C ⥤ Arrow D))
    (e : ∀ i : I, ∀ X : C, (Φ i).obj X ≅ (Ψ i).obj X) :
    arrowFailureSupport P Φ = arrowFailureSupport P Ψ := by
  apply Set.ext
  intro i
  constructor
  · rintro ⟨X, hX⟩
    have hP : P ((Φ i).obj X).hom ↔ P ((Ψ i).obj X).hom :=
      P.arrow_iso_iff (e i X)
    exact ⟨X, fun hΨ => hX (hP.mpr hΨ)⟩
  · rintro ⟨X, hX⟩
    have hP : P ((Φ i).obj X).hom ↔ P ((Ψ i).obj X).hom :=
      P.arrow_iso_iff (e i X)
    exact ⟨X, fun hΦ => hX (hP.mp hΦ)⟩

/-- **Isomorphisms of complete diagrams preserve failure support.** For an
isomorphism-invariant morphism property, a natural isomorphism at each index
identifies the supports while retaining every commutative square of the diagrams.

Source: derived here. -/
theorem arrowFailureSupport_congr_natIso (P : MorphismProperty D) [P.RespectsIso]
    (Φ Ψ : I → (C ⥤ Arrow D)) (e : ∀ i : I, Φ i ≅ Ψ i) :
    arrowFailureSupport P Φ = arrowFailureSupport P Ψ :=
  arrowFailureSupport_congr_iso P Φ Ψ (fun i X => (e i).app X)

/-- **Reindexing pulls back failures.** For any map \(\rho:J\to I\), the failure
support of \(\Phi_{\rho(j)}\) is \(\rho^{-1}(\operatorname{Fail}_P(\Phi))\).
The map of index types need not be injective or surjective.

Source: derived here. -/
theorem arrowFailureSupport_reindex (P : MorphismProperty D)
    (Φ : I → (C ⥤ Arrow D)) (ρ : J → I) :
    arrowFailureSupport P (fun j => Φ (ρ j)) = ρ ⁻¹' arrowFailureSupport P Φ :=
  rfl

/-- **The failures seen by a reindexing.** The image of the reindexed failure
support is the original failure support intersected with the range of the index
map. Thus reindexing retains exactly the failures at indices it visits.

Source: derived here. -/
theorem image_arrowFailureSupport_reindex (P : MorphismProperty D)
    (Φ : I → (C ⥤ Arrow D)) (ρ : J → I) :
    ρ '' arrowFailureSupport P (fun j => Φ (ρ j)) =
      arrowFailureSupport P Φ ∩ Set.range ρ := by
  apply Set.ext
  intro i
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨hj, ⟨j, rfl⟩⟩
  · rintro ⟨hi, ⟨j, hj⟩⟩
    refine ⟨j, ?_, hj⟩
    change ρ j ∈ arrowFailureSupport P Φ
    rw [hj]
    exact hi

/-- **Surjective reindexing detects the absence of failures.** If every original
index is visited, the reindexed support is empty exactly when the original
support is empty. No assumption on either category is added.

Source: derived here. -/
theorem arrowFailureSupport_reindex_eq_empty_iff (P : MorphismProperty D)
    (Φ : I → (C ⥤ Arrow D)) (ρ : J → I) (hρ : Function.Surjective ρ) :
    arrowFailureSupport P (fun j => Φ (ρ j)) = ∅ ↔
      arrowFailureSupport P Φ = ∅ := by
  rw [arrowFailureSupport_eq_empty_iff, arrowFailureSupport_eq_empty_iff]
  constructor
  · intro h i X
    obtain ⟨j, rfl⟩ := hρ i
    exact h j X
  · intro h j X
    exact h (ρ j) X

/-- **Restriction can remove failure witnesses.** For a functor \(H:C'\to C\),
precomposing all arrow diagrams with \(H\) gives a failure support contained in
the original support. A surviving witness is the actual image \(H(X')\).

Source: derived here. -/
theorem arrowFailureSupport_precomposition_subset (P : MorphismProperty D)
    (Φ : I → (C ⥤ Arrow D)) (H : C' ⥤ C) :
    arrowFailureSupport P (fun i => H ⋙ Φ i) ⊆ arrowFailureSupport P Φ := by
  rintro i ⟨X, hX⟩
  exact ⟨H.obj X, hX⟩

end CategoryTheory.FunctorFamily
