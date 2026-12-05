/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.ModelCategory.DerivedAdjunctionCompositionCoherence

/-! Tests for three composable derived adjunctions and their identity, with separate choices. -/

public section

set_option autoImplicit false

universe uC uD uE uF vC vD vE vF

open CategoryTheory MorphismProperty HomotopicalAlgebra
open HomotopicalAlgebra.DerivedFunctorCoherence
open HomotopicalAlgebra.DerivedAdjunctionCoherence

namespace DerivedAdjunctionCompositionClients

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

/-- The left route uses the two original q maps, in the N-image of the original square. -/
theorem left_route_uses_q (X : C) :
    (tripleLeftComparison adj adj₂ adj₃ qC qD qE).app ((projection C).obj X) =
      (projection F).map (N.map (qE.Q.map (M.map (qD.q.app (L.obj (qC.Q.obj X)))))) ≫
        (projection F).map (N.map (qE.q.app (M.obj (L.obj (qC.Q.obj X))))) := by
  change (left adj₃ qE).map
      ((leftCompositionIso adj adj₂ qC qD).hom.app ((projection C).obj X)) ≫
    (leftCompositionIso (adj.comp adj₂) adj₃ qC qE).hom.app ((projection C).obj X) = _
  rw [leftCompositionIso_app, leftCompositionIso_app]
  exact congrArg (fun g => g ≫ (projection F).map (N.map (qE.q.app (M.obj (L.obj (qC.Q.obj X))))))
    (left_map adj₃ qE (M.map (qD.q.app (L.obj (qC.Q.obj X)))))

/-- The right route uses the two original r maps, independently of the left choices. -/
theorem right_route_uses_r (Y : F) :
    (tripleRightComparison adj adj₂ adj₃ rD rE rF).app ((projection F).obj Y) =
      (projection C).map (R.map (S.map (rE.r.app (T.obj (rF.R.obj Y))))) ≫
        (projection C).map (R.map (rD.r.app (S.obj (rE.R.obj (T.obj (rF.R.obj Y)))))) := by
  change (rightCompositionIso (adj.comp adj₂) adj₃ rE rF).hom.app ((projection F).obj Y) ≫
    (rightCompositionIso adj adj₂ rD rE).hom.app ((projection E).obj (T.obj (rF.R.obj Y))) = _
  rw [rightCompositionIso_app, rightCompositionIso_app]
  rfl

example (X : (weakEquivalences C).Localization) (Y : (weakEquivalences F).Localization)
    (f : (left (adj.comp (adj₂.comp adj₃)) qC).obj X ⟶ Y)
    (g : X ⟶ (right (adj.comp (adj₂.comp adj₃)) rF).obj Y) :
    let composite := (chosenAdjunction adj qC rD).comp
      ((chosenAdjunction adj₂ qD rE).comp (chosenAdjunction adj₃ qE rF))
    let direct := homEquiv (adj.comp (adj₂.comp adj₃)) qC rF X Y
    let cmpL := (tripleLeftComparisonAssoc adj adj₂ adj₃ qC qD qE).app X
    let cmpR := (tripleRightComparisonAssoc adj adj₂ adj₃ rD rE rF).app Y
    (composite.homEquiv X Y (cmpL ≫ f) = direct f ≫ cmpR) ∧
      ((composite.homEquiv X Y).symm (g ≫ cmpR) = cmpL ≫ direct.symm g) :=
  ⟨triple_hom_mate_assoc adj adj₂ adj₃ qC qD rD qE rE rF X Y f,
    triple_hom_mate_assoc_symm adj adj₂ adj₃ qC qD rD qE rE rF X Y g⟩

example (X Y : (weakEquivalences D).Localization) (f : X ⟶ Y) :
    let h := homEquiv (Adjunction.id (C := D)) qD rD X Y
    let cmpL := (leftIdentityIso qD).hom.app X
    let cmpR := (rightIdentityIso rD).hom.app Y
    h (cmpL ≫ f) = f ≫ cmpR ∧ h.symm (f ≫ cmpR) = cmpL ≫ f :=
  ⟨identity_hom_mate qD rD X Y f, identity_hom_mate_symm qD rD X Y f⟩

end DerivedAdjunctionCompositionClients
