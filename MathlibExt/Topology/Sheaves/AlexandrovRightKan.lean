/-
Copyright (c) 2026 Tsutomu Okano. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tsutomu Okano
-/
module

public import MathlibExt.Topology.Sheaves.AlexandrovEquivalence
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction

/-!
# Right Kan extension from principal upper opens

The dense-basis comparison identifies an actual sheaf with the right Kan extension of
its principal-open diagram. The pointwise Kan cone gives its value on any open as a
limit over principal opens contained in that open.
-/

@[expose] public noncomputable section

universe v u w

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Topology

namespace Alexandrov

variable {X : Type v} [TopologicalSpace X] [Preorder X] [Topology.IsUpperSet X]
variable {C : Type u} [Category.{w} C] [HasLimitsOfSize.{v, v} C]

instance sheaf_principals_isRightKanExtension (F : TopCat.Sheaf C (TopCat.of X)) :
    F.obj.IsRightKanExtension (𝟙 (principals X ⋙ F.obj)) := by
  let B := (principals X).leftOp
  have hUnit : IsIso ((B.op.ranAdjunction C).unit.app F.obj) := by
    rw [← B.sheafAdjunctionCocontinuous_unit_app_hom C
      (⊥ : GrothendieckTopology Xᵒᵖ) (Opens.grothendieckTopology X) F]
    let e := (B.sheafAdjunctionCocontinuous C
      (⊥ : GrothendieckTopology Xᵒᵖ) (Opens.grothendieckTopology X)).toEquivalence
    haveI : IsIso ((B.sheafAdjunctionCocontinuous C
        (⊥ : GrothendieckTopology Xᵒᵖ) (Opens.grothendieckTopology X)).unit.app F) := by
      change IsIso (e.unitIso.hom.app F)
      infer_instance
    change IsIso ((TopCat.Sheaf.forget C (TopCat.of X)).map
      ((B.sheafAdjunctionCocontinuous C
        (⊥ : GrothendieckTopology Xᵒᵖ) (Opens.grothendieckTopology X)).unit.app F))
    infer_instance
  have hKan := (B.op.isIso_ranAdjunction_unit_app_iff F.obj).1 hUnit
  have h := (Functor.isRightKanExtension_iff_precomp
    (F' := F.obj) (G := opOp X) (α := 𝟙 (B.op ⋙ F.obj))).1 hKan
  have hP : opOp X ⋙ B.op = principals X := rfl
  have hα : (Functor.associator (opOp X) B.op F.obj).hom =
      𝟙 ((opOp X ⋙ B.op) ⋙ F.obj) := by
    ext x
    rfl
  have h' : F.obj.IsRightKanExtension (𝟙 ((opOp X ⋙ B.op) ⋙ F.obj)) := by
    simpa only [Functor.whiskerLeft_id', Category.comp_id, hα] using h
  exact hP ▸ h'

/-- The native pointwise Kan cone of a sheaf is limiting at every open. -/
def isLimit_sheafPrincipalKanCone (F : TopCat.Sheaf C (TopCat.of X)) (U : Opens X) :
    IsLimit ((Functor.RightExtension.mk F.obj (𝟙 (principals X ⋙ F.obj))).coneAt (op U)) :=
  Functor.isPointwiseRightKanExtensionOfIsRightKanExtension
    F.obj (𝟙 (principals X ⋙ F.obj)) (op U)

/-- Sections on an open are the limit of the principal-open diagram over its points. -/
def openSectionsIsoLimit (F : TopCat.Sheaf C (TopCat.of X)) (U : Opens X) :
    F.obj.obj (op U) ≅
      limit (StructuredArrow.proj (op U) (principals X) ⋙ (principals X ⋙ F.obj)) :=
  (isLimit_sheafPrincipalKanCone F U).conePointUniqueUpToIso (limit.isLimit _)

@[reassoc (attr := simp)]
lemma openSectionsIsoLimit_hom_π (F : TopCat.Sheaf C (TopCat.of X)) (U : Opens X)
    (a : StructuredArrow (op U) (principals X)) :
    (openSectionsIsoLimit F U).hom ≫
      limit.π (StructuredArrow.proj (op U) (principals X) ⋙ (principals X ⋙ F.obj)) a =
    F.obj.map a.hom := by
  have h := limit.conePointUniqueUpToIso_hom_comp (isLimit_sheafPrincipalKanCone F U) a
  change (openSectionsIsoLimit F U).hom ≫
    limit.π (StructuredArrow.proj (op U) (principals X) ⋙ (principals X ⋙ F.obj)) a =
    F.obj.map a.hom ≫ 𝟙 _ at h
  simpa only [Category.comp_id] using h

end Alexandrov
