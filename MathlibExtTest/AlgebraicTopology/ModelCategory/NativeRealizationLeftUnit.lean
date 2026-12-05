/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SimplicialSet.DerivedNativeRealizationLeftUnit

/-!
# The native left unit in the canonical weak-equivalence localization

Check the literal constant zero-simplex diagram, an arbitrary original generator, and both
chosen counits in the localized comparison.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

universe w wκ

open CategoryTheory Limits MorphismProperty Opposite MonoidalCategory HomotopicalAlgebra
open SSet.RealizationDiagonalGenerators
  (generator realization realizationUnitIso leftUnitMap scalar unitDiagram)
open SSet.DerivedNativeRealizationTensor

namespace NativeRealizationLeftUnitTest

/-- The point-set equation on the generator with arbitrary original weight and coefficient. -/
theorem generator_eq (X : SimplicialObject SSet.{w}) {m i : SimplexCategory} (u : m ⟶ i)
    (x : ((unitDiagram.{w} ⊗ X).obj (op i)).obj (op m)) :
    ((SSet.RealizationDiagonalGenerators.comparison unitDiagram.{w} X ≫
      (realizationUnitIso.{w}.hom ▷ realization.obj X) ≫
        (λ_ (realization.obj X)).hom).app (op m)) (generator (unitDiagram.{w} ⊗ X) u x) =
      (realization.map (leftUnitMap X)).app (op m) (generator (unitDiagram.{w} ⊗ X) u x) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app
    (SSet.RealizationDiagonalGenerators.comparison_left_unit X) (op m)) _

variable [ModelCategory SSet.{w}]
  {κ : Cardinal.{wκ}} [Fact κ.IsRegular] [OrderBot κ.ord.ToType]
  (d : CofibrantGenerationData SSet.{w} κ)
  {U : SSet.{w}ᵒᵖ ⥤ SSet.{w} ⥤ SSet.{w}} (tc : scalar.{w} ⊣₂ U)
  {L : SSet.{w} → SSet.{w} ⥤ SSet.{w}ᵒᵖ} (sk : ∀ X, L X ⊣ U.flip.obj X)
  (cof_cof : ∀ ⦃K K' : SSet.{w}⦄ (k : K ⟶ K') ⦃A B : SSet.{w}⦄ (i : A ⟶ B),
    Mono k → cofibrations SSet.{w} i →
      cofibrations SSet.{w} (Functor.PushoutObjObj.ofHasPushout scalar k i).ι)
  (cof_triv : ∀ ⦃K K' : SSet.{w}⦄ (k : K ⟶ K') ⦃A B : SSet.{w}⦄ (i : A ⟶ B),
    Mono k → trivialCofibrations SSet.{w} i →
      trivialCofibrations SSet.{w} (Functor.PushoutObjObj.ofHasPushout scalar k i).ι)
  (hcof : cofibrations SSet.{w} = monomorphisms SSet.{w})

local notation "loc" => MorphismProperty.Q (weakEquivalences SSet)
local notation "dl" => MorphismProperty.Q diagramWeak
local notation "R" => SimplicialObject.reedyStructure
local notation "Q" =>
  @CofibrantReplacementData.Q _ _ (ReedyModel.generatedModelCategory R d) (replacement d)
local notation "q" =>
  @CofibrantReplacementData.q _ _ (ReedyModel.generatedModelCategory R d) (replacement d)

example (X : SimplicialObject SSet.{w}) :
    (leftUnitBridgeIso d tc sk cof_cof cof_triv hcof loc X).hom =
      (loc).map (realization.map ((q).app ((Q).obj unitDiagram.{w} ⊗ (Q).obj X) ≫
        ((q).app unitDiagram.{w} ▷ (Q).obj X))) ∧
    (chosenUnitIso d tc sk cof_cof cof_triv hcof loc).hom =
      (loc).map (realization.map ((q).app unitDiagram.{w}) ≫ realizationUnitIso.{w}.hom) :=
  ⟨rfl, rfl⟩

example (X : SimplicialObject SSet.{w}) :
    (leftUnitBridgeIso d tc sk cof_cof cof_triv hcof loc X).inv ≫
      onOriginal d tc sk cof_cof cof_triv hcof loc dl unitDiagram.{w} X ≫
      (loc).map (chosenUnitMap d ▷ realization.obj ((Q).obj X)) ≫
      (loc).map (λ_ (realization.obj ((Q).obj X))).hom =
    (loc).map (realization.map (leftUnitMap ((Q).obj X))) :=
  localized_left_unit d tc sk cof_cof cof_triv hcof loc dl X

end NativeRealizationLeftUnitTest
