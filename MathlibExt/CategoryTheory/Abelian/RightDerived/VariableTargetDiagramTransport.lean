/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.TargetTransportMixedNaturality
public import MathlibExt.CategoryTheory.Abelian.RightDerived.CoefficientDiagramLimits

/-!
# Variable target diagrams and canonical derived transport

The existing derived coefficient-diagram functor applies to the raw
composition diagram of an additive functor and a diagram of target
functors. The canonical target comparison identifies it with ordinary
postcomposition of the original derived functor. Source and target
transformations are unrestricted and commute with this identification.
Each component is the canonical target comparison.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits

universe uJ vJ uC vC uD vD uE vE

namespace CategoryTheory.Functor

variable {J : Type uJ} [Category.{vJ} J]
  {C : Type uC} [Category.{vC} C] [Abelian C] [HasInjectiveResolutions C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]

/-- The canonical comparison for a variable target is an Iso of the existing diagrams. -/
def variableTargetDiagramTransportIso (F : C ⥤ D) [F.Additive]
    (U : J ⥤ (D ⥤ E)) [∀ j, (U.obj j).Additive]
    [∀ j, (U.obj j).PreservesHomology] (n : ℕ) :
    (U ⋙ (whiskeringLeft C D E).obj F).rightDerivedMappedDiagram (𝟭 E) n ≅
      U ⋙ (whiskeringLeft C D E).obj (F.rightDerived n) :=
  NatIso.ofComponents (fun j => F.rightDerivedCompIso (U.obj j) n) (by
    intro j k f
    exact rightDerivedCompIso_hom_naturality_target F (U.obj j) (U.obj k) (U.map f) n)

/-- Every component is the original target comparison, with the original inverse. -/
theorem variableTargetDiagramTransportIso_app (F : C ⥤ D) [F.Additive]
    (U : J ⥤ (D ⥤ E)) [∀ j, (U.obj j).Additive]
    [∀ j, (U.obj j).PreservesHomology] (n : ℕ) (j : J) :
    (variableTargetDiagramTransportIso F U n).app j =
      F.rightDerivedCompIso (U.obj j) n := rfl

/-- Source coefficients commute with the whole variable-target diagram. -/
theorem variableTargetDiagramTransportIso_source_naturality
    (F F' : C ⥤ D) [F.Additive] [F'.Additive] (α : F ⟶ F')
    (U : J ⥤ (D ⥤ E)) [∀ j, (U.obj j).Additive]
    [∀ j, (U.obj j).PreservesHomology] (n : ℕ) :
    rightDerivedMappedDiagramMap
        (U ⋙ (whiskeringLeft C D E).obj F)
        (U ⋙ (whiskeringLeft C D E).obj F')
        (whiskerLeft U ((whiskeringLeft C D E).map α)) (𝟭 E) n ≫
        (variableTargetDiagramTransportIso F' U n).hom =
      (variableTargetDiagramTransportIso F U n).hom ≫
        whiskerLeft U ((whiskeringLeft C D E).map (NatTrans.rightDerived α n)) := by
  apply NatTrans.ext
  funext j
  exact rightDerivedCompIso_hom_naturality_coefficient F F' α (U.obj j) n

/-- Noninvertible transformations of target diagrams preserve the same components. -/
theorem variableTargetDiagramTransportIso_target_naturality
    (F : C ⥤ D) [F.Additive] (U V : J ⥤ (D ⥤ E))
    [∀ j, (U.obj j).Additive] [∀ j, (V.obj j).Additive]
    [∀ j, (U.obj j).PreservesHomology] [∀ j, (V.obj j).PreservesHomology]
    (τ : U ⟶ V) (n : ℕ) :
    rightDerivedMappedDiagramMap
        (U ⋙ (whiskeringLeft C D E).obj F)
        (V ⋙ (whiskeringLeft C D E).obj F)
        (whiskerRight τ ((whiskeringLeft C D E).obj F)) (𝟭 E) n ≫
        (variableTargetDiagramTransportIso F V n).hom =
      (variableTargetDiagramTransportIso F U n).hom ≫
        whiskerRight τ ((whiskeringLeft C D E).obj (F.rightDerived n)) := by
  apply NatTrans.ext
  funext j
  exact rightDerivedCompIso_hom_naturality_target F (U.obj j) (V.obj j) (τ.app j) n

/-- The two variable diagram coefficient routes agree before any target comparison. -/
theorem variableTargetDiagramTransport_mixed_interchange
    (F F' : C ⥤ D) [F.Additive] [F'.Additive] (α : F ⟶ F')
    (U V : J ⥤ (D ⥤ E))
    [∀ j, (U.obj j).Additive] [∀ j, (V.obj j).Additive]
    (τ : U ⟶ V) (n : ℕ) :
    rightDerivedMappedDiagramMap
        (U ⋙ (whiskeringLeft C D E).obj F)
        (U ⋙ (whiskeringLeft C D E).obj F')
        (whiskerLeft U ((whiskeringLeft C D E).map α)) (𝟭 E) n ≫
      rightDerivedMappedDiagramMap
        (U ⋙ (whiskeringLeft C D E).obj F')
        (V ⋙ (whiskeringLeft C D E).obj F')
        (whiskerRight τ ((whiskeringLeft C D E).obj F')) (𝟭 E) n =
    rightDerivedMappedDiagramMap
        (U ⋙ (whiskeringLeft C D E).obj F)
        (V ⋙ (whiskeringLeft C D E).obj F)
        (whiskerRight τ ((whiskeringLeft C D E).obj F)) (𝟭 E) n ≫
      rightDerivedMappedDiagramMap
        (V ⋙ (whiskeringLeft C D E).obj F)
        (V ⋙ (whiskeringLeft C D E).obj F')
        (whiskerLeft V ((whiskeringLeft C D E).map α)) (𝟭 E) n := by
  apply NatTrans.ext
  funext j
  exact targetTransport_rightDerived_interchange F F' (U.obj j) (V.obj j)
    α (τ.app j) n

/-- Each mixed diagram map has the same property after its two endpoint comparisons. -/
theorem variableTargetDiagramTransport_mixed_property_iff
    (F F' : C ⥤ D) [F.Additive] [F'.Additive] (α : F ⟶ F')
    (U V : J ⥤ (D ⥤ E))
    [∀ j, (U.obj j).Additive] [∀ j, (V.obj j).Additive]
    [∀ j, (U.obj j).PreservesHomology] [∀ j, (V.obj j).PreservesHomology]
    (τ : U ⟶ V) (P : MorphismProperty E) [P.RespectsIso]
    (n : ℕ) (j : J) (X : C) :
    P ((NatTrans.rightDerived
        (whiskerRight α (U.obj j) ≫ whiskerLeft F' (τ.app j)) n).app X) ↔
      P ((U.obj j).map ((NatTrans.rightDerived α n).app X) ≫
        (τ.app j).app ((F'.rightDerived n).obj X)) :=
  rightDerived_mixed_coefficient_property_iff F F' (U.obj j) (V.obj j)
    α (τ.app j) P n X

end CategoryTheory.Functor
