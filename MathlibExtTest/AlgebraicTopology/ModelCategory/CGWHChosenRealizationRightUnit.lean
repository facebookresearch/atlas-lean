/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SimplicialSet.CGWHChosenRealizationRightUnit

/-!
# The native geometric right unit in the canonical localizations

Test the original CGWH point, both generated counits, and the right unit equation with
the previously descended comparison and both of its exact factorization maps.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

universe u v wκ

open CategoryTheory Limits MorphismProperty MonoidalCategory HomotopicalAlgebra
open SSet.RealizationDiagonalGenerators
  (realization scalar unitDiagram realizationUnitIso rightUnitMap)
open SSet.DerivedNativeRealizationTensor

namespace CGWHChosenRealizationRightUnitTest

/-- The unitor uses the first projection of the original product with the native point. -/
theorem exact_unitor_map (A : CGWH.{u, v}) :
    (cgwhPointRightUnitor A).hom = (Limits.prod.fst : A ⨯ CGWH.point.{u, v} ⟶ A) := rfl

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
    (localizedGeometricRightUnitBridge hfib d tc sk cof_cof cof_triv hcof loc X).hom =
      (loc).map (SSet.toCGWH.{u, v}.map (realization.map
        ((q).app ((Q).obj X ⊗ (Q).obj unitDiagram.{v}) ≫
          ((Q).obj X ◁ (q).app unitDiagram.{v})))) ∧
    (localizedGeometricUnitIso hfib d tc sk cof_cof cof_triv hcof loc).hom =
      (loc).map (SSet.toCGWH.{u, v}.map
        (realization.map ((q).app unitDiagram.{v}) ≫ realizationUnitIso.{v}.hom) ≫
          geometricUnitToPoint.{u, v}.hom) :=
  ⟨rfl, rfl⟩

example (X : SimplicialObject SSet.{v}) :
    let A := SSet.toCGWH.{u, v}.obj (realization.obj ((Q).obj X))
    (localizedGeometricRightUnitBridge hfib d tc sk cof_cof cof_triv hcof loc X).inv ≫
      (sFac).inv.app (X, unitDiagram.{v}) ≫
      (desc).hom.app ((dl).obj X, (dl).obj unitDiagram.{v}) ≫
      (tFac).hom.app (X, unitDiagram.{v}) ≫
      (loc).map (Limits.prod.map (𝟙 A) (chosenGeometricUnitMap d)) ≫
      (loc).map (Limits.prod.fst : A ⨯ CGWH.point.{u, v} ⟶ A) =
    (loc).map (SSet.toCGWH.map (realization.map (rightUnitMap ((Q).obj X)))) :=
  descendedGeometricComparison_right_unit hfib d tc sk cof_cof cof_triv hcof loc dl X

end CGWHChosenRealizationRightUnitTest
