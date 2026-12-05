/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.ModelCategory.CompletedComparisonDiagram
public import MathlibExt.AlgebraicTopology.ModelCategory.CompletedAttachmentCorner

/-!
# Exact transport of completed comparison steps

The completion cocone identifies the old successor composite with the earlier
completion leg. The induced pushout isomorphism changes only the source of
the completed step; its target is the unchanged later completed stage. This
gives an isomorphism of whole arrows, preserving both original endpoint maps.
-/
@[expose] public section

noncomputable section
set_option autoImplicit false
universe u v uJ vJ
open CategoryTheory Limits
namespace HomotopicalAlgebra.CompletedComparisonStepTransport

variable {C : Type u} [Category.{v} C] [HasPushouts C]
  {J : Type uJ} [Category.{vJ} J] {F G : J ⥤ C}
  (α : F ⟶ G) (d : Cocone F) {i j : J} (f : i ⟶ j)

def sourceMap :
    pushout (α.app i) (F.map f ≫ d.ι.app j) ⟶ pushout (α.app i) (d.ι.app i) :=
  pushout.map (α.app i) (F.map f ≫ d.ι.app j) (α.app i) (d.ι.app i)
    (𝟙 (G.obj i)) (𝟙 d.pt) (𝟙 (F.obj i))
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans ((d.w f).trans (Category.id_comp _).symm))

/-- The source isomorphism uses the exact original completion cocone equation. -/
def sourceIso : pushout (α.app i) (F.map f ≫ d.ι.app j) ≅
    (CompletedComparisonDiagram.diagram α d).obj i := by
  have hIso : IsIso (sourceMap α d f) := by
    unfold sourceMap
    exact @pushout.map_isIso C _ _ _ _ _ _ _
      _ _ _ _ _ _ _ _ _ _ _
      (Iso.refl (G.obj i)).isIso_hom (Iso.refl d.pt).isIso_hom (Iso.refl (F.obj i)).isIso_hom
  exact @asIso C _ _ _ (sourceMap α d f) hIso

private theorem source_inl :
    pushout.inl (α.app i) (F.map f ≫ d.ι.app j) ≫ (sourceIso α d f).hom =
      pushout.inl (α.app i) (d.ι.app i) := by
  change pushout.inl _ _ ≫ sourceMap α d f = _
  unfold sourceMap
  rw [pushout.map, pushout.inl_desc]
  exact Category.id_comp _

private theorem source_inr :
    pushout.inr (α.app i) (F.map f ≫ d.ι.app j) ≫ (sourceIso α d f).hom =
      pushout.inr (α.app i) (d.ι.app i) := by
  change pushout.inr _ _ ≫ sourceMap α d f = _
  unfold sourceMap
  rw [pushout.map, pushout.inr_desc]
  exact Category.id_comp _

/-- The transported step retains the original larger-stage map and completion endpoint. -/
theorem step_square :
    (sourceIso α d f).hom ≫ (CompletedComparisonDiagram.diagram α d).map f =
      CompletedAttachmentCorner.step (F.map f) (α.app i) (α.app j) (G.map f)
        (α.naturality f) (d.ι.app j) := by
  apply pushout.hom_ext
  · refine (Category.assoc _ _ _).symm.trans ?_
    exact (congrArg (fun l => l ≫ (CompletedComparisonDiagram.diagram α d).map f)
      (source_inl α d f)).trans ((CompletedComparisonDiagram.map_inl α d f).trans
        (CompletedAttachmentCorner.step_inl (F.map f) (α.app i)
          (α.app j) (G.map f) (α.naturality f) (d.ι.app j)).symm)
  · refine (Category.assoc _ _ _).symm.trans ?_
    exact (congrArg (fun l => l ≫ (CompletedComparisonDiagram.diagram α d).map f)
      (source_inr α d f)).trans ((CompletedComparisonDiagram.map_inr α d f).trans
        (CompletedAttachmentCorner.step_inr (F.map f) (α.app i)
          (α.app j) (G.map f) (α.naturality f) (d.ι.app j)).symm)

/-- The exact completed comparison is an isomorphism of the original whole successor arrows. -/
def arrowIso : Arrow.mk (CompletedAttachmentCorner.step (F.map f) (α.app i)
      (α.app j) (G.map f) (α.naturality f) (d.ι.app j)) ≅
    Arrow.mk ((CompletedComparisonDiagram.diagram α d).map f) :=
  Arrow.isoMk (sourceIso α d f) (Iso.refl _) ((step_square α d f).trans (Category.comp_id _).symm)

end HomotopicalAlgebra.CompletedComparisonStepTransport
