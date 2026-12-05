/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SimplicialSet.CGWHChosenRealizationAssociativity

/-!
# The native geometric associativity in the canonical localizations

Check the original product projections, the actual replacement counits, and both nested
comparison routes through the original localization charts.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

universe u v wκ

open CategoryTheory Limits MorphismProperty MonoidalCategory HomotopicalAlgebra
open SSet.RealizationDiagonalGenerators (realization scalar)
open SSet.DerivedNativeRealizationTensor

namespace CGWHChosenRealizationAssociativityTest

/-- The CGWH associator uses precisely the three projections of the original product. -/
theorem exact_associator_maps (A B C : CGWH.{u, v}) :
    (Limits.prod.associator A B C).hom ≫ Limits.prod.fst = Limits.prod.fst ≫ Limits.prod.fst ∧
    (Limits.prod.associator A B C).hom ≫ Limits.prod.snd ≫ Limits.prod.fst =
      Limits.prod.fst ≫ Limits.prod.snd ∧
    (Limits.prod.associator A B C).hom ≫ Limits.prod.snd ≫ Limits.prod.snd = Limits.prod.snd := by
  simp [Limits.prod.associator]

variable [ModelCategory SSet.{v}]
  (hfib : fibrations SSet.{v} = SSet.modelCategoryQuillen.J.{v}.rlp)
  {κ : Cardinal.{wκ}} [Fact κ.IsRegular] [OrderBot κ.ord.ToType]
  (d : CofibrantGenerationData SSet.{v} κ)
  {U : SSet.{v}ᵒᵖ ⥤ SSet.{v} ⥤ SSet.{v}} (tc : scalar.{v} ⊣₂ U)
  {V : SSet.{v} → SSet.{v} ⥤ SSet.{v}ᵒᵖ} (sk : ∀ X, V X ⊣ U.flip.obj X)
  (cof_cof : ∀ ⦃K K' : SSet.{v}⦄ (k : K ⟶ K') ⦃A B : SSet.{v}⦄ (i : A ⟶ B),
    Mono k → cofibrations SSet.{v} i →
      cofibrations SSet.{v} (Functor.PushoutObjObj.ofHasPushout scalar k i).ι)
  (cof_triv : ∀ ⦃K K' : SSet.{v}⦄ (k : K ⟶ K') ⦃A B : SSet.{v}⦄ (i : A ⟶ B),
    Mono k → trivialCofibrations SSet.{v} i →
      trivialCofibrations SSet.{v} (Functor.PushoutObjObj.ofHasPushout scalar k i).ι)
  (hcof : cofibrations SSet.{v} = monomorphisms SSet.{v})

local notation "loc" => MorphismProperty.Q CGWH.weakHomotopyEquivalences
local notation "dl" => MorphismProperty.Q diagramWeak
local notation "R" => SimplicialObject.reedyStructure
local notation "Q" =>
  @CofibrantReplacementData.Q _ _ (ReedyModel.generatedModelCategory R d) (replacement d)
local notation "q" =>
  @CofibrantReplacementData.q _ _ (ReedyModel.generatedModelCategory R d) (replacement d)
local notation "sFac" => geometricSourceFac hfib d tc sk cof_cof cof_triv hcof loc dl
local notation "tFac" => geometricTargetFac hfib d tc sk cof_cof cof_triv hcof loc dl
local notation "desc" => descendedGeometricComparison hfib d tc sk cof_cof cof_triv hcof loc dl

example (A B C : SimplicialObject SSet.{v}) :
    (localizedGeometricLeftBridge hfib d tc sk cof_cof cof_triv hcof loc A B C).hom =
      (loc).map (SSet.toCGWH.{u, v}.map (realization.map
        ((q).app ((Q).obj (A ⊗ B) ⊗ C) ≫ ((q).app (A ⊗ B) ▷ C)))) ∧
    (localizedGeometricRightBridge hfib d tc sk cof_cof cof_triv hcof loc A B C).hom =
      (loc).map (SSet.toCGWH.{u, v}.map (realization.map
        ((q).app (A ⊗ (Q).obj (B ⊗ C)) ≫ (A ◁ (q).app (B ⊗ C))))) :=
  ⟨rfl, rfl⟩

example (X Y : SimplicialObject SSet.{v}) :
    geometricInCharts hfib d tc sk cof_cof cof_triv hcof loc dl X Y =
      (sFac).inv.app (X, Y) ≫ (desc).hom.app ((dl).obj X, (dl).obj Y) ≫
        (tFac).hom.app (X, Y) := rfl

example (X Y Z : SimplicialObject SSet.{v}) :
    let A := (Q).obj X
    let B := (Q).obj Y
    let C := (Q).obj Z
    let a := SSet.toCGWH.{u, v}.obj (realization.obj A)
    let b := SSet.toCGWH.{u, v}.obj (realization.obj B)
    let c := SSet.toCGWH.{u, v}.obj (realization.obj C)
    (localizedGeometricLeftBridge hfib d tc sk cof_cof cof_triv hcof loc A B C).inv ≫
      geometricInCharts hfib d tc sk cof_cof cof_triv hcof loc dl (A ⊗ B) Z ≫
      (loc).map (Limits.prod.map (geometricForward d X Y) (𝟙 c)) ≫
      (loc).map (Limits.prod.associator a b c).hom =
    (loc).map (SSet.toCGWH.map (realization.map (α_ A B C).hom)) ≫
      (localizedGeometricRightBridge hfib d tc sk cof_cof cof_triv hcof loc A B C).inv ≫
      geometricInCharts hfib d tc sk cof_cof cof_triv hcof loc dl X (B ⊗ C) ≫
      (loc).map (Limits.prod.map (𝟙 a) (geometricForward d Y Z)) :=
  descendedGeometricComparison_associativity hfib d tc sk cof_cof cof_triv hcof loc dl X Y Z

end CGWHChosenRealizationAssociativityTest
