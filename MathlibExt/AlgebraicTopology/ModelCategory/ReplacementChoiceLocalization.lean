/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua, Codex
module

public import MathlibExt.AlgebraicTopology.ModelCategory.ReplacementChoiceComparisons
public import Mathlib.CategoryTheory.Localization.Predicate

/-!
# Natural localized comparisons of the complete original replacement choices

The actual weak counits and units become invertible natural transformations
after localization. Their compositions compare any two retained choices on
all objects and morphisms. The comparison is compatible with the original
augmentations and satisfies identity and composition coherence.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
universe u v

open CategoryTheory Limits MorphismProperty

namespace HomotopicalAlgebra.GeneratedFunctorialReplacements.Data

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  (d e k : GeneratedFunctorialReplacements.Data (C := C))

/-- The complete original weak counit is projected without changing any component. -/
def qProjection : d.Q ⋙ (MorphismProperty.Q (weakEquivalences C)) ⟶ (MorphismProperty.Q
  (weakEquivalences C)) :=
  Functor.whiskerRight d.q (MorphismProperty.Q (weakEquivalences C)) ≫
    (MorphismProperty.Q (weakEquivalences C)).leftUnitor.hom

/-- Each projected counit component is the localization of the same original counit. -/
theorem qProjection_app (X : C) :
    (qProjection d).app X = (MorphismProperty.Q (weakEquivalences C)).map (d.q.app X) := by
  change (MorphismProperty.Q (weakEquivalences C)).map (d.q.app X) ≫ 𝟙 _ = _
  exact Category.comp_id _

/-- The complete original weak counit becomes an invertible natural transformation. -/
instance qProjection_isIso : IsIso (qProjection d) := by
  have h : ∀ X : C, IsIso ((qProjection d).app X) := by
    intro X
    rw [qProjection_app]
    exact _root_.CategoryTheory.Localization.inverts
      (MorphismProperty.Q (weakEquivalences C)) (weakEquivalences C) _ (d.q_trivialFibration X).2
  let := h
  exact NatIso.isIso_of_isIso_app _

/-- The actual projected Q counit is the full natural comparison to the original identity. -/
def qProjectionIso : d.Q ⋙ (MorphismProperty.Q (weakEquivalences C)) ≅ (MorphismProperty.Q
  (weakEquivalences C)) :=
  asIso (qProjection d)

/-- Two complete original Q choices compare naturally through their own actual counits. -/
def qChoiceIso : d.Q ⋙ (MorphismProperty.Q (weakEquivalences C)) ≅ e.Q ⋙ (MorphismProperty.Q
  (weakEquivalences C)) :=
  qProjectionIso d ≪≫ (qProjectionIso e).symm

/-- The comparison keeps both original projected counit maps. -/
theorem qChoiceIso_hom_app (X : C) :
    (qChoiceIso d e).hom.app X =
      (qProjection d).app X ≫ (qProjectionIso e).inv.app X := rfl

/-- The complete original counits commute with the localized choice comparison. -/
theorem qChoiceIso_counits :
    (qChoiceIso d e).hom ≫ qProjection e = qProjection d := by
  change (qProjection d ≫ inv (qProjection e)) ≫ qProjection e = qProjection d
  simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]

/-- Every original morphism is compatible with the entire Q choice isomorphism. -/
theorem qChoiceIso_naturality {X Y : C} (f : X ⟶ Y) :
    (d.Q ⋙ (MorphismProperty.Q (weakEquivalences C))).map f ≫ (qChoiceIso d e).hom.app Y =
      (qChoiceIso d e).hom.app X ≫ (e.Q ⋙ (MorphismProperty.Q (weakEquivalences C))).map f :=
  (qChoiceIso d e).hom.naturality f

/-- Comparing a complete Q choice with itself is the identity natural isomorphism. -/
theorem qChoiceIso_refl : qChoiceIso d d = Iso.refl (d.Q ⋙ (MorphismProperty.Q (weakEquivalences
  C))) := by
  apply Iso.ext
  change qProjection d ≫ inv (qProjection d) = 𝟙 _
  exact IsIso.hom_inv_id _

/-- Successive full Q choice comparisons satisfy their exact composition law. -/
theorem qChoiceIso_trans :
    qChoiceIso d e ≪≫ qChoiceIso e k = qChoiceIso d k := by
  apply Iso.ext
  change (qProjection d ≫ inv (qProjection e)) ≫
      (qProjection e ≫ inv (qProjection k)) = qProjection d ≫ inv (qProjection k)
  calc
    (qProjection d ≫ inv (qProjection e)) ≫ (qProjection e ≫ inv (qProjection k)) =
        qProjection d ≫ ((inv (qProjection e) ≫ qProjection e) ≫ inv (qProjection k)) := by
      simp only [Category.assoc]
    _ = qProjection d ≫ inv (qProjection k) := by
      rw [IsIso.inv_hom_id, Category.id_comp]

/-- The complete original weak unit is projected without changing any component. -/
def rProjection : (MorphismProperty.Q (weakEquivalences C)) ⟶ d.R ⋙ (MorphismProperty.Q
  (weakEquivalences C)) :=
  (MorphismProperty.Q (weakEquivalences C)).leftUnitor.inv ≫
    Functor.whiskerRight d.r (MorphismProperty.Q (weakEquivalences C))

/-- Each projected unit component is the localization of the same original unit. -/
theorem rProjection_app (X : C) :
    (rProjection d).app X = (MorphismProperty.Q (weakEquivalences C)).map (d.r.app X) := by
  change 𝟙 _ ≫ (MorphismProperty.Q (weakEquivalences C)).map (d.r.app X) = _
  exact Category.id_comp _

/-- The complete original weak unit becomes an invertible natural transformation. -/
instance rProjection_isIso : IsIso (rProjection d) := by
  have h : ∀ X : C, IsIso ((rProjection d).app X) := by
    intro X
    rw [rProjection_app]
    exact _root_.CategoryTheory.Localization.inverts
      (MorphismProperty.Q (weakEquivalences C)) (weakEquivalences C) _ (d.r_trivialCofibration X).2
  let := h
  exact NatIso.isIso_of_isIso_app _

/-- The actual projected R unit is the full natural comparison from the original identity. -/
def rProjectionIso : (MorphismProperty.Q (weakEquivalences C)) ≅ d.R ⋙ (MorphismProperty.Q
  (weakEquivalences C)) :=
  asIso (rProjection d)

/-- Two complete original R choices compare naturally through their own actual units. -/
def rChoiceIso : d.R ⋙ (MorphismProperty.Q (weakEquivalences C)) ≅ e.R ⋙ (MorphismProperty.Q
  (weakEquivalences C)) :=
  (rProjectionIso d).symm ≪≫ rProjectionIso e

/-- The comparison keeps both original projected unit maps. -/
theorem rChoiceIso_hom_app (X : C) :
    (rChoiceIso d e).hom.app X =
      (rProjectionIso d).inv.app X ≫ (rProjection e).app X := rfl

/-- The complete original units commute with the localized choice comparison. -/
theorem rChoiceIso_units :
    rProjection d ≫ (rChoiceIso d e).hom = rProjection e := by
  change rProjection d ≫ (inv (rProjection d) ≫ rProjection e) = rProjection e
  simp only [← Category.assoc, IsIso.hom_inv_id, Category.id_comp]

/-- Every original morphism is compatible with the entire R choice isomorphism. -/
theorem rChoiceIso_naturality {X Y : C} (f : X ⟶ Y) :
    (d.R ⋙ (MorphismProperty.Q (weakEquivalences C))).map f ≫ (rChoiceIso d e).hom.app Y =
      (rChoiceIso d e).hom.app X ≫ (e.R ⋙ (MorphismProperty.Q (weakEquivalences C))).map f :=
  (rChoiceIso d e).hom.naturality f

/-- Comparing a complete R choice with itself is the identity natural isomorphism. -/
theorem rChoiceIso_refl : rChoiceIso d d = Iso.refl (d.R ⋙ (MorphismProperty.Q (weakEquivalences
  C))) := by
  apply Iso.ext
  change inv (rProjection d) ≫ rProjection d = 𝟙 _
  exact IsIso.inv_hom_id _

/-- Successive full R choice comparisons satisfy their exact composition law. -/
theorem rChoiceIso_trans :
    rChoiceIso d e ≪≫ rChoiceIso e k = rChoiceIso d k := by
  apply Iso.ext
  change (inv (rProjection d) ≫ rProjection e) ≫
      (inv (rProjection e) ≫ rProjection k) = inv (rProjection d) ≫ rProjection k
  calc
    (inv (rProjection d) ≫ rProjection e) ≫ (inv (rProjection e) ≫ rProjection k) =
        inv (rProjection d) ≫ ((rProjection e ≫ inv (rProjection e)) ≫ rProjection k) := by
      simp only [Category.assoc]
    _ = inv (rProjection d) ≫ rProjection k := by
      rw [IsIso.hom_inv_id, Category.id_comp]

end HomotopicalAlgebra.GeneratedFunctorialReplacements.Data
