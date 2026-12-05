/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.ModelCategory.DerivedAdjunctionCoherence

/-!
# Associativity of the chosen derived adjunction compositors

The two routes for a chain of three Quillen adjunctions give the same Hom
comparison. At each middle category the left and right choices are independent.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

universe uC uD uE uF vC vD vE vF

open CategoryTheory Functor MorphismProperty
open HomotopicalAlgebra.DerivedFunctorCoherence

namespace HomotopicalAlgebra.DerivedAdjunctionCoherence

variable {C : Type uC} [Category.{vC} C] [ModelCategory C]
  {D : Type uD} [Category.{vD} D] [ModelCategory D]
  {E : Type uE} [Category.{vE} E] [ModelCategory E]
  {F : Type uF} [Category.{vF} F] [ModelCategory F]
  {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) [adj.IsQuillenAdjunction]
  {M : D ⥤ E} {S : E ⥤ D} (adj₂ : M ⊣ S) [adj₂.IsQuillenAdjunction]
  {N : E ⥤ F} {T : F ⥤ E} (adj₃ : N ⊣ T) [adj₃.IsQuillenAdjunction]
  (qC : GeneratedFunctorialReplacements.Data (C := C))
  (qD rD : GeneratedFunctorialReplacements.Data (C := D))
  (qE rE : GeneratedFunctorialReplacements.Data (C := E))
  (rF : GeneratedFunctorialReplacements.Data (C := F))

/-- First compare the first two left derived functors, then compare with the third. -/
abbrev tripleLeftComparison :
    ((left adj qC ⋙ left adj₂ qD) ⋙ left adj₃ qE) ⟶ left ((adj.comp adj₂).comp adj₃) qC :=
  whiskerRight (leftCompositionIso adj adj₂ qC qD).hom (left adj₃ qE) ≫
    (leftCompositionIso (adj.comp adj₂) adj₃ qC qE).hom

/-- First compare the direct right derived functor with the last right functor
composed with the first-two composite, then compare that composite. -/
abbrev tripleRightComparison :
    right ((adj.comp adj₂).comp adj₃) rF ⟶ (right adj₃ rF ⋙ (right adj₂ rE ⋙ right adj rD)) :=
  (rightCompositionIso (adj.comp adj₂) adj₃ rE rF).hom ≫
    whiskerLeft (right adj₃ rF) (rightCompositionIso adj adj₂ rD rE).hom

/-- The left-associated routes intertwine the full forward Hom functions for the
three chosen derived adjunctions and the direct derived composite. -/
theorem triple_hom_mate (X : (weakEquivalences C).Localization)
    (Y : (weakEquivalences F).Localization)
    (f : (left ((adj.comp adj₂).comp adj₃) qC).obj X ⟶ Y) :
    ((((chosenAdjunction adj qC rD).comp (chosenAdjunction adj₂ qD rE)).comp
        (chosenAdjunction adj₃ qE rF)).homEquiv X Y)
      ((tripleLeftComparison adj adj₂ adj₃ qC qD qE).app X ≫ f) =
    homEquiv ((adj.comp adj₂).comp adj₃) qC rF X Y f ≫
      (tripleRightComparison adj adj₂ adj₃ rD rE rF).app Y := by
  let first := chosenAdjunction adj qC rD
  let second := chosenAdjunction adj₂ qD rE
  let third := chosenAdjunction adj₃ qE rF
  let pair := chosenAdjunction (adj.comp adj₂) qC rE
  let α := (leftCompositionIso adj adj₂ qC qD).hom.app X
  let γ := (leftCompositionIso (adj.comp adj₂) adj₃ qC qE).hom.app X
  let β := (rightCompositionIso adj adj₂ rD rE).hom.app ((right adj₃ rF).obj Y)
  let δ := (rightCompositionIso (adj.comp adj₂) adj₃ rE rF).hom.app Y
  have whiskered : (((first.comp second).comp third).homEquiv X Y)
        ((left adj₃ qE).map α ≫ (γ ≫ f)) =
      ((pair.comp third).homEquiv X Y) (γ ≫ f) ≫ β := by
    rw [Adjunction.comp_homEquiv (first.comp second) third, Adjunction.comp_homEquiv pair third]
    simp only [Equiv.trans_apply, Functor.comp_obj, third.homEquiv_naturality_left]
    exact composition_hom_mate_of_separate_choices adj qC rD adj₂ qD rE X
      ((right adj₃ rF).obj Y) (third.homEquiv _ Y (γ ≫ f))
  have combined : ((pair.comp third).homEquiv X Y) (γ ≫ f) =
      homEquiv ((adj.comp adj₂).comp adj₃) qC rF X Y f ≫ δ :=
    composition_hom_mate_of_separate_choices (adj.comp adj₂) qC rE adj₃ qE rF X Y f
  change (((first.comp second).comp third).homEquiv X Y) (((left adj₃ qE).map α ≫ γ) ≫ f) =
    homEquiv ((adj.comp adj₂).comp adj₃) qC rF X Y f ≫ (δ ≫ β)
  rw [Category.assoc, whiskered, combined, Category.assoc]

/-- The inverse Hom functions intertwine the same two natural transformations. -/
theorem triple_hom_mate_symm (X : (weakEquivalences C).Localization)
    (Y : (weakEquivalences F).Localization)
    (g : X ⟶ (right ((adj.comp adj₂).comp adj₃) rF).obj Y) :
    ((((chosenAdjunction adj qC rD).comp (chosenAdjunction adj₂ qD rE)).comp
        (chosenAdjunction adj₃ qE rF)).homEquiv X Y).symm
      (g ≫ (tripleRightComparison adj adj₂ adj₃ rD rE rF).app Y) =
    (tripleLeftComparison adj adj₂ adj₃ qC qD qE).app X ≫
      (homEquiv ((adj.comp adj₂).comp adj₃) qC rF X Y).symm g := by
  apply ((((chosenAdjunction adj qC rD).comp (chosenAdjunction adj₂ qD rE)).comp
    (chosenAdjunction adj₃ qE rF)).homEquiv X Y).injective
  rw [Equiv.apply_symm_apply, triple_hom_mate, Equiv.apply_symm_apply]

/-- The second route first compares the last two left derived functors. -/
abbrev tripleLeftComparisonAssoc :
    (left adj qC ⋙ (left adj₂ qD ⋙ left adj₃ qE)) ⟶ left (adj.comp (adj₂.comp adj₃)) qC :=
  whiskerLeft (left adj qC) (leftCompositionIso adj₂ adj₃ qD qE).hom ≫
    (leftCompositionIso adj (adj₂.comp adj₃) qC qD).hom

/-- The second right route compares the last two right derived functors before
the last whiskering by the first right derived functor. -/
abbrev tripleRightComparisonAssoc :
    right (adj.comp (adj₂.comp adj₃)) rF ⟶ ((right adj₃ rF ⋙ right adj₂ rE) ⋙ right adj rD) :=
  (rightCompositionIso adj (adj₂.comp adj₃) rD rF).hom ≫
    whiskerRight (rightCompositionIso adj₂ adj₃ rE rF).hom (right adj rD)

omit [ModelCategory C] [ModelCategory D] [ModelCategory E] [ModelCategory F]
  [adj.IsQuillenAdjunction] [adj₂.IsQuillenAdjunction] [adj₃.IsQuillenAdjunction] in
private theorem source_comp_assoc : (adj.comp adj₂).comp adj₃ = adj.comp (adj₂.comp adj₃) := by
  apply Adjunction.ext
  ext X
  simp only [Adjunction.comp_unit_app, Functor.comp_map, Functor.comp_obj, Functor.map_comp,
    Category.assoc]

private theorem chosen_hom_congr {first second : L ⊣ R} [first.IsQuillenAdjunction]
    [second.IsQuillenAdjunction] (h : first = second) (q : GeneratedFunctorialReplacements.Data
      (C := C)) (r : GeneratedFunctorialReplacements.Data (C := D))
    (X : (weakEquivalences C).Localization) (Y : (weakEquivalences D).Localization)
    (f : (left first q).obj X ⟶ Y) : homEquiv first q r X Y f = homEquiv second q r X Y f := by
  cases h
  rfl

/-- The same mate equality holds with the other parenthesization. The two
comparison maps are identified by the original left and right associators. -/
theorem triple_hom_mate_assoc (X : (weakEquivalences C).Localization)
    (Y : (weakEquivalences F).Localization)
    (f : (left (adj.comp (adj₂.comp adj₃)) qC).obj X ⟶ Y) :
    (((chosenAdjunction adj qC rD).comp ((chosenAdjunction adj₂ qD rE).comp
        (chosenAdjunction adj₃ qE rF))).homEquiv X Y)
      ((tripleLeftComparisonAssoc adj adj₂ adj₃ qC qD qE).app X ≫ f) =
    homEquiv (adj.comp (adj₂.comp adj₃)) qC rF X Y f ≫
      (tripleRightComparisonAssoc adj adj₂ adj₃ rD rE rF).app Y := by
  have hLeft : (tripleLeftComparison adj adj₂ adj₃ qC qD qE).app X =
      (tripleLeftComparisonAssoc adj adj₂ adj₃ qC qD qE).app X := by
    simpa only [tripleLeftComparison, tripleLeftComparisonAssoc, NatTrans.comp_app,
      Functor.associator_hom_app, Category.id_comp] using
      congr_app (left_associativity adj adj₂ adj₃ qC qD qE) X
  have hRight : (tripleRightComparison adj adj₂ adj₃ rD rE rF).app Y =
      (tripleRightComparisonAssoc adj adj₂ adj₃ rD rE rF).app Y := by
    simpa only [tripleRightComparison, tripleRightComparisonAssoc, NatTrans.comp_app,
      Functor.associator_hom_app, Category.comp_id] using
      congr_app (right_associativity adj adj₂ adj₃ rD rE rF) Y
  have h := triple_hom_mate adj adj₂ adj₃ qC qD rD qE rE rF X Y f
  have hHom := chosen_hom_congr (source_comp_assoc adj adj₂ adj₃) qC rF X Y f
  rw [hLeft, hRight, hHom] at h
  simp only [Adjunction.comp_homEquiv, Equiv.trans_apply, Functor.comp_obj] at h ⊢
  exact h

/-- The inverse Hom comparison also commutes with the second parenthesization. -/
theorem triple_hom_mate_assoc_symm (X : (weakEquivalences C).Localization)
    (Y : (weakEquivalences F).Localization)
    (g : X ⟶ (right (adj.comp (adj₂.comp adj₃)) rF).obj Y) :
    (((chosenAdjunction adj qC rD).comp ((chosenAdjunction adj₂ qD rE).comp
        (chosenAdjunction adj₃ qE rF))).homEquiv X Y).symm
      (g ≫ (tripleRightComparisonAssoc adj adj₂ adj₃ rD rE rF).app Y) =
    (tripleLeftComparisonAssoc adj adj₂ adj₃ qC qD qE).app X ≫
      (homEquiv (adj.comp (adj₂.comp adj₃)) qC rF X Y).symm g := by
  apply (((chosenAdjunction adj qC rD).comp ((chosenAdjunction adj₂ qD rE).comp
    (chosenAdjunction adj₃ qE rF))).homEquiv X Y).injective
  rw [Equiv.apply_symm_apply, triple_hom_mate_assoc, Equiv.apply_symm_apply]

section Identity

variable (q r : GeneratedFunctorialReplacements.Data (C := C))

/-- The derived identity unit, followed by the right image of the left identity
comparison, is the right identity comparison, for separate `q` and `r`. -/
theorem identity_unit_mate :
    (chosenAdjunction (Adjunction.id (C := C)) q r).unit ≫
        whiskerRight (leftIdentityIso q).hom (right (Adjunction.id (C := C)) r) =
      (rightIdentityIso r).hom := by
  apply Localization.natTrans_ext (projection C) (weakEquivalences C)
  intro X
  have hq : (leftIdentityIso q).hom.app ((projection C).obj X) =
      (leftComparison (Adjunction.id (C := C)) q).app X := by
    rw [leftIdentityIso_app, leftComparison_app, Functor.id_map]
  change (chosenAdjunction (Adjunction.id (C := C)) q r).unit.app ((projection C).obj X) ≫
    (right (Adjunction.id (C := C)) r).map ((leftIdentityIso q).hom.app ((projection C).obj X)) =
      (rightIdentityIso r).hom.app ((projection C).obj X)
  rw [hq, unit_fac, rightComparison_app, rightIdentityIso_app]
  change (projection C).map (𝟙 X) ≫ (projection C).map (r.r.app X) = _
  rw [CategoryTheory.Functor.map_id, Category.id_comp]

/-- Under the original identity comparators, the forward derived Hom map
agrees with the identity adjunction's Hom map, for separate `q` and `r`. -/
theorem identity_hom_mate (X Y : (weakEquivalences C).Localization) (f : X ⟶ Y) :
    homEquiv (Adjunction.id (C := C)) q r X Y ((leftIdentityIso q).hom.app X ≫ f) =
      f ≫ (rightIdentityIso r).hom.app Y := by
  have h := congr_app (identity_unit_mate q r) X
  simp only [NatTrans.comp_app, Functor.whiskerRight_app] at h
  change (chosenAdjunction (Adjunction.id (C := C)) q r).unit.app X ≫
    (right (Adjunction.id (C := C)) r).map ((leftIdentityIso q).hom.app X) = _ at h
  rw [Adjunction.homEquiv_unit, Functor.map_comp, ← Category.assoc, h]
  exact ((rightIdentityIso r).hom.naturality f).symm

/-- The inverse derived Hom map agrees with the same identity comparison. -/
theorem identity_hom_mate_symm (X Y : (weakEquivalences C).Localization) (f : X ⟶ Y) :
    (homEquiv (Adjunction.id (C := C)) q r X Y).symm (f ≫ (rightIdentityIso r).hom.app Y) =
      (leftIdentityIso q).hom.app X ≫ f := by
  apply (homEquiv (Adjunction.id (C := C)) q r X Y).injective
  rw [Equiv.apply_symm_apply, identity_hom_mate]

end Identity

end HomotopicalAlgebra.DerivedAdjunctionCoherence
