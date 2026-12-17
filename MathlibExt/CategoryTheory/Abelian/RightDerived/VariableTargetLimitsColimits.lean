/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.VariableTargetDiagramTransport
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic

/-!
# Limits and colimits of variable-target derived transport

The original diagram comparison induces limit and colimit isomorphisms.
Their characteristic equations retain the original projections and
inclusions. Coefficient transformations commute with these isomorphisms.
The construction takes limits and colimits of these comparison
diagrams in the functor category.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits

universe uJ vJ uC vC uD vD uE vE

namespace CategoryTheory.Functor

variable {J : Type uJ} [Category.{vJ} J]
  {C : Type uC} [Category.{vC} C] [Abelian C] [HasInjectiveResolutions C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  (F : C ⥤ D) [F.Additive]
  (U : J ⥤ (D ⥤ E)) [∀ j, (U.obj j).Additive]
  [∀ j, (U.obj j).PreservesHomology] (n : ℕ)

section Limits

variable [HasLimitsOfShape J (C ⥤ E)]

/-- The canonical comparison of the two actual variable-target limits. -/
def variableTargetLimitTransportIso :
    limit ((U ⋙ (whiskeringLeft C D E).obj F).rightDerivedMappedDiagram (𝟭 E) n) ≅
      limit (U ⋙ (whiskeringLeft C D E).obj (F.rightDerived n)) :=
  (lim (J := J) (C := C ⥤ E)).mapIso (variableTargetDiagramTransportIso F U n)

/-- The forward limit comparison retains every original limit projection. -/
@[reassoc]
theorem variableTargetLimitTransportIso_hom_π (j : J) :
    (variableTargetLimitTransportIso F U n).hom ≫
        limit.π (U ⋙ (whiskeringLeft C D E).obj (F.rightDerived n)) j =
      limit.π
        ((U ⋙ (whiskeringLeft C D E).obj F).rightDerivedMappedDiagram (𝟭 E) n) j ≫
        (F.rightDerivedCompIso (U.obj j) n).hom := by
  exact limMap_π (variableTargetDiagramTransportIso F U n).hom j

/-- The inverse limit comparison retains the same projected inverse components. -/
@[reassoc]
theorem variableTargetLimitTransportIso_inv_π (j : J) :
    (variableTargetLimitTransportIso F U n).inv ≫
        limit.π
          ((U ⋙ (whiskeringLeft C D E).obj F).rightDerivedMappedDiagram (𝟭 E) n) j =
      limit.π (U ⋙ (whiskeringLeft C D E).obj (F.rightDerived n)) j ≫
        (F.rightDerivedCompIso (U.obj j) n).inv := by
  exact limMap_π (variableTargetDiagramTransportIso F U n).inv j

/-- A source coefficient transformation commutes with the actual limit comparison. -/
theorem variableTargetLimitTransportIso_source_naturality
    (F' : C ⥤ D) [F'.Additive] (α : F ⟶ F') :
    lim.map (rightDerivedMappedDiagramMap
        (U ⋙ (whiskeringLeft C D E).obj F)
        (U ⋙ (whiskeringLeft C D E).obj F')
        (whiskerLeft U ((whiskeringLeft C D E).map α)) (𝟭 E) n) ≫
        (variableTargetLimitTransportIso F' U n).hom =
      (variableTargetLimitTransportIso F U n).hom ≫
        lim.map (whiskerLeft U
          ((whiskeringLeft C D E).map (NatTrans.rightDerived α n))) := by
  change lim.map _ ≫ lim.map _ = lim.map _ ≫ lim.map _
  rw [← Functor.map_comp, ← Functor.map_comp,
    variableTargetDiagramTransportIso_source_naturality]

/-- Noninvertible target transformations commute with the same limit comparison. -/
theorem variableTargetLimitTransportIso_target_naturality
    (V : J ⥤ (D ⥤ E)) [∀ j, (V.obj j).Additive]
    [∀ j, (V.obj j).PreservesHomology] (τ : U ⟶ V) :
    lim.map (rightDerivedMappedDiagramMap
        (U ⋙ (whiskeringLeft C D E).obj F)
        (V ⋙ (whiskeringLeft C D E).obj F)
        (whiskerRight τ ((whiskeringLeft C D E).obj F)) (𝟭 E) n) ≫
        (variableTargetLimitTransportIso F V n).hom =
      (variableTargetLimitTransportIso F U n).hom ≫
        lim.map (whiskerRight τ
          ((whiskeringLeft C D E).obj (F.rightDerived n))) := by
  change lim.map _ ≫ lim.map _ = lim.map _ ≫ lim.map _
  rw [← Functor.map_comp, ← Functor.map_comp,
    variableTargetDiagramTransportIso_target_naturality]

end Limits

section Colimits

variable [HasColimitsOfShape J (C ⥤ E)]

/-- The canonical comparison of the two actual variable-target colimits. -/
def variableTargetColimitTransportIso :
    colimit ((U ⋙ (whiskeringLeft C D E).obj F).rightDerivedMappedDiagram (𝟭 E) n) ≅
      colimit (U ⋙ (whiskeringLeft C D E).obj (F.rightDerived n)) :=
  (colim (J := J) (C := C ⥤ E)).mapIso (variableTargetDiagramTransportIso F U n)

/-- The forward colimit comparison retains each original colimit inclusion. -/
@[reassoc]
theorem ι_variableTargetColimitTransportIso_hom (j : J) :
    colimit.ι
        ((U ⋙ (whiskeringLeft C D E).obj F).rightDerivedMappedDiagram (𝟭 E) n) j ≫
        (variableTargetColimitTransportIso F U n).hom =
      (F.rightDerivedCompIso (U.obj j) n).hom ≫
        colimit.ι (U ⋙ (whiskeringLeft C D E).obj (F.rightDerived n)) j := by
  exact colimMap_ι (variableTargetDiagramTransportIso F U n).hom j

/-- The inverse colimit comparison retains each original inverse component. -/
@[reassoc]
theorem ι_variableTargetColimitTransportIso_inv (j : J) :
    colimit.ι (U ⋙ (whiskeringLeft C D E).obj (F.rightDerived n)) j ≫
        (variableTargetColimitTransportIso F U n).inv =
      (F.rightDerivedCompIso (U.obj j) n).inv ≫ colimit.ι
        ((U ⋙ (whiskeringLeft C D E).obj F).rightDerivedMappedDiagram (𝟭 E) n) j := by
  exact colimMap_ι (variableTargetDiagramTransportIso F U n).inv j

/-- Source coefficient transformations commute with the actual colimit comparison. -/
theorem variableTargetColimitTransportIso_source_naturality
    (F' : C ⥤ D) [F'.Additive] (α : F ⟶ F') :
    colim.map (rightDerivedMappedDiagramMap
        (U ⋙ (whiskeringLeft C D E).obj F)
        (U ⋙ (whiskeringLeft C D E).obj F')
        (whiskerLeft U ((whiskeringLeft C D E).map α)) (𝟭 E) n) ≫
        (variableTargetColimitTransportIso F' U n).hom =
      (variableTargetColimitTransportIso F U n).hom ≫ colim.map
        (whiskerLeft U ((whiskeringLeft C D E).map (NatTrans.rightDerived α n))) := by
  change colim.map _ ≫ colim.map _ = colim.map _ ≫ colim.map _
  rw [← Functor.map_comp, ← Functor.map_comp,
    variableTargetDiagramTransportIso_source_naturality]

/-- Target coefficient transformations commute with the same colimit comparison. -/
theorem variableTargetColimitTransportIso_target_naturality
    (V : J ⥤ (D ⥤ E)) [∀ j, (V.obj j).Additive]
    [∀ j, (V.obj j).PreservesHomology] (τ : U ⟶ V) :
    colim.map (rightDerivedMappedDiagramMap
        (U ⋙ (whiskeringLeft C D E).obj F)
        (V ⋙ (whiskeringLeft C D E).obj F)
        (whiskerRight τ ((whiskeringLeft C D E).obj F)) (𝟭 E) n) ≫
        (variableTargetColimitTransportIso F V n).hom =
      (variableTargetColimitTransportIso F U n).hom ≫ colim.map
        (whiskerRight τ ((whiskeringLeft C D E).obj (F.rightDerived n))) := by
  change colim.map _ ≫ colim.map _ = colim.map _ ≫ colim.map _
  rw [← Functor.map_comp, ← Functor.map_comp,
    variableTargetDiagramTransportIso_target_naturality]

end Colimits

end CategoryTheory.Functor
