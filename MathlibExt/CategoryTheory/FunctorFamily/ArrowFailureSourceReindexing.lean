/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.FunctorFamily.ArrowFailureDegree

/-!
# Source reindexing of morphism-property failure profiles

Let \(\Phi_i:C\to\operatorname{Arr}(D)\) be arrow diagrams and \(P\) a morphism
property on \(D\). Precomposing with \(H:C'\to C\) transports every original
uniform bound and can remove failure witnesses. If every object of \(C\) is
isomorphic to some \(H(Y)\), an arrow-isomorphism-invariant property retains
all original failure witnesses. The support, uniform bounds and exact degrees
then reflect through source precomposition.

The source and target categories have independent object and hom universes.
No additive or exactness structure is imposed on the reindexing functor.

Source: derived here.
-/

@[expose] public noncomputable section

universe uI uJ uC vC uC' vC' uD vD

namespace CategoryTheory.FunctorFamily

variable {I : Type uI} {J : Type uJ}
  {C : Type uC} [Category.{vC} C]
  {C' : Type uC'} [Category.{vC'} C']
  {D : Type uD} [Category.{vD} D]

/-- **Object-isomorphism covers preserve failure support.** Let
\(\Phi_i:C\to\operatorname{Arr}(D)\) be arrow diagrams and \(P\) an
arrow-isomorphism-invariant morphism property on \(D\). If every \(X\in C\)
is isomorphic to some \(H(Y)\), with \(H:C'\to C\), the failure support
of \(\Phi_i\circ H\) equals the original support. The image representative
supplies an actual source-object witness.

Source: derived here. -/
theorem arrowFailureSupport_precomposition_eq_of_objIsoCover
    (P : MorphismProperty D) [P.RespectsIso] (Φ : I → (C ⥤ Arrow D))
    (H : C' ⥤ C) (hH : ∀ X : C, ∃ Y : C', Nonempty (H.obj Y ≅ X)) :
    arrowFailureSupport P (fun i => H ⋙ Φ i) = arrowFailureSupport P Φ := by
  apply Set.ext
  intro i
  change (∃ Y : C', ¬ P ((Φ i).obj (H.obj Y)).hom) ↔
    ∃ X : C, ¬ P ((Φ i).obj X).hom
  constructor
  · rintro ⟨Y, hY⟩
    exact ⟨H.obj Y, hY⟩
  · rintro ⟨X, hX⟩
    obtain ⟨Y, ⟨e⟩⟩ := hH X
    refine ⟨Y, ?_⟩
    intro hP
    exact hX ((P.arrow_iso_iff ((Φ i).mapIso e)).mp hP)

/-- **Index pullback with an object-isomorphism cover.** For arrow diagrams
\(\Phi_i:C\to\operatorname{Arr}(D)\), a morphism property \(P\) invariant
under arrow isomorphisms, and \(\rho:J\to I\), let \(H:C'\to C\) cover
every object up to isomorphism. The reindexed source diagrams have failure
support \(\rho^{-1}(\operatorname{Fail}_P(\Phi))\). Neither index map nor
source functor needs to be faithful.

Source: derived here. -/
theorem arrowFailureSupport_reindex_precomposition_eq_of_objIsoCover
    (P : MorphismProperty D) [P.RespectsIso] (Φ : I → (C ⥤ Arrow D))
    (ρ : J → I) (H : C' ⥤ C)
    (hH : ∀ X : C, ∃ Y : C', Nonempty (H.obj Y ≅ X)) :
    arrowFailureSupport P (fun j => H ⋙ Φ (ρ j)) =
      ρ ⁻¹' arrowFailureSupport P Φ := by
  rw [arrowFailureSupport_reindex P (fun i => H ⋙ Φ i) ρ,
    arrowFailureSupport_precomposition_eq_of_objIsoCover P Φ H hH]

/-- **A natural source retraction preserves failure support.** For diagrams
\(\Phi_i:C\to\operatorname{Arr}(D)\) and an arrow-isomorphism-invariant
property \(P\), suppose \(H:C'\to C\), \(K:C\to C'\), and
\(\varepsilon:H\circ K\cong1_C\). Every \(X\) has image representative
\(K(X)\), so precomposition with \(H\) preserves the failure support.

Source: derived here. -/
theorem arrowFailureSupport_precomposition_eq_of_retraction
    (P : MorphismProperty D) [P.RespectsIso] (Φ : I → (C ⥤ Arrow D))
    (H : C' ⥤ C) (K : C ⥤ C') (ε : K ⋙ H ≅ 𝟭 C) :
    arrowFailureSupport P (fun i => H ⋙ Φ i) = arrowFailureSupport P Φ :=
  arrowFailureSupport_precomposition_eq_of_objIsoCover P Φ H
    (fun X => ⟨K.obj X, ⟨ε.app X⟩⟩)

namespace ArrowFailure

/-- **Source precomposition transports every uniform bound.** Let
\(\Phi_n:C\to\operatorname{Arr}(D)\) be arrow diagrams, \(P\) any morphism
property, and \(H:C'\to C\) any functor. If every original map beyond \(d\)
has \(P\), every reindexed map beyond \(d\) has \(P\), since its actual
source object is \(H(Y)\). Isomorphism invariance is not needed in this direction.

Source: derived here. -/
theorem HoldsAbove.precomposition {P : MorphismProperty D}
    {Φ : ℕ → (C ⥤ Arrow D)} {d : ℕ} (h : HoldsAbove P Φ d) (H : C' ⥤ C) :
    HoldsAbove P (fun n => H ⋙ Φ n) d := by
  intro n hn Y
  exact h n hn (H.obj Y)

/-- **Object-isomorphism covers reflect uniform bounds.** For arrow diagrams
\(\Phi_n:C\to\operatorname{Arr}(D)\) and an arrow-isomorphism-invariant
property \(P\), suppose every \(X\in C\) is isomorphic to an image under
\(H:C'\to C\). Uniform bounds at every \(d\) then agree between the original
and source-reindexed families, without additive or exactness assumptions on \(H\).

Source: derived here. -/
theorem holdsAbove_precomposition_iff_of_objIsoCover
    (P : MorphismProperty D) [P.RespectsIso] (Φ : ℕ → (C ⥤ Arrow D))
    (H : C' ⥤ C) (hH : ∀ X : C, ∃ Y : C', Nonempty (H.obj Y ≅ X)) (d : ℕ) :
    HoldsAbove P (fun n => H ⋙ Φ n) d ↔ HoldsAbove P Φ d := by
  rw [holdsAbove_iff_forall_le, holdsAbove_iff_forall_le,
    arrowFailureSupport_precomposition_eq_of_objIsoCover P Φ H hH]

/-- **Object-isomorphism covers reflect exact failure degrees.** Let
\(\Phi_n:C\to\operatorname{Arr}(D)\) be arrow diagrams and \(P\) invariant
under arrow isomorphisms. If every object of \(C\) is isomorphic to an image
under \(H:C'\to C\), exact failure degree \(d\) is preserved and reflected.
The image representative retains the actual boundary failure witness.

Source: derived here. -/
theorem hasDimension_precomposition_iff_of_objIsoCover
    (P : MorphismProperty D) [P.RespectsIso] (Φ : ℕ → (C ⥤ Arrow D))
    (H : C' ⥤ C) (hH : ∀ X : C, ∃ Y : C', Nonempty (H.obj Y ≅ X)) (d : ℕ) :
    HasDimension P (fun n => H ⋙ Φ n) d ↔ HasDimension P Φ d := by
  change (HoldsAbove P (fun n => H ⋙ Φ n) d ∧
      d ∈ arrowFailureSupport P (fun n => H ⋙ Φ n)) ↔
    (HoldsAbove P Φ d ∧ d ∈ arrowFailureSupport P Φ)
  rw [holdsAbove_precomposition_iff_of_objIsoCover P Φ H hH d,
    arrowFailureSupport_precomposition_eq_of_objIsoCover P Φ H hH]

end ArrowFailure

end CategoryTheory.FunctorFamily
