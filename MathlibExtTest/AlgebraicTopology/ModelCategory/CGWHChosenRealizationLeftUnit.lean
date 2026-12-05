/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SimplicialSet.CGWHChosenRealizationLeftUnit

/-!
# The native geometric left unit in the canonical localizations

Check the original point and second product projection, the two literal replacement
counits, and the left unit equation through the actual localization factorization maps.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

universe u v wκ

open CategoryTheory Limits MorphismProperty MonoidalCategory HomotopicalAlgebra
open SSet.RealizationDiagonalGenerators
  (realization scalar unitDiagram realizationUnitIso leftUnitMap)
open SSet.DerivedNativeRealizationTensor

namespace CGWHChosenRealizationLeftUnitTest

/-- The left unitor is the second projection from the original product. -/
theorem exact_unitor_map (A : CGWH.{u, v}) :
    (cgwhPointLeftUnitor A).hom = (Limits.prod.snd : CGWH.point.{u, v} ⨯ A ⟶ A) := rfl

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

example (X : SimplicialObject SSet.{v}) :
    (localizedGeometricLeftUnitBridge hfib d tc sk cof_cof cof_triv hcof loc X).hom =
      (loc).map (SSet.toCGWH.{u, v}.map (realization.map
        ((q).app ((Q).obj unitDiagram.{v} ⊗ (Q).obj X) ≫
          ((q).app unitDiagram.{v} ▷ (Q).obj X)))) ∧
    (localizedGeometricUnitIso hfib d tc sk cof_cof cof_triv hcof loc).hom =
      (loc).map (SSet.toCGWH.{u, v}.map
        (realization.map ((q).app unitDiagram.{v}) ≫ realizationUnitIso.{v}.hom) ≫
          geometricUnitToPoint.{u, v}.hom) :=
  ⟨rfl, rfl⟩

example (X : SimplicialObject SSet.{v}) :
    let A := SSet.toCGWH.{u, v}.obj (realization.obj ((Q).obj X))
    (localizedGeometricLeftUnitBridge hfib d tc sk cof_cof cof_triv hcof loc X).inv ≫
      (sFac).inv.app (unitDiagram.{v}, X) ≫
      (desc).hom.app ((dl).obj unitDiagram.{v}, (dl).obj X) ≫
      (tFac).hom.app (unitDiagram.{v}, X) ≫
      (loc).map (Limits.prod.map (chosenGeometricUnitMap d) (𝟙 A)) ≫
      (loc).map (Limits.prod.snd : CGWH.point.{u, v} ⨯ A ⟶ A) =
    (loc).map (SSet.toCGWH.map (realization.map (leftUnitMap ((Q).obj X)))) :=
  descendedGeometricComparison_left_unit hfib d tc sk cof_cof cof_triv hcof loc dl X

end CGWHChosenRealizationLeftUnitTest
