/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SimplicialSet.DerivedNativeRealizationRightUnit

/-!
# The native right unit in the canonical weak-equivalence localization

Check the literal constant zero-simplex diagram, arbitrary original coend generators, and
both generated counits in the localized right unit comparison.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

universe w wκ

open CategoryTheory Limits MorphismProperty Opposite MonoidalCategory HomotopicalAlgebra
open SSet.RealizationDiagonalGenerators
  (generator realization realizationConstIso realizationUnitIso rightUnitMap scalar unitDiagram)
open SSet.DerivedNativeRealizationTensor
open scoped Simplicial

namespace NativeRealizationRightUnitTest

/-- The unit realization retains the original coefficient even on a nonidentity weight. -/
theorem constant_zero_generator {m i : SimplexCategory} (u : m ⟶ i)
    (x : (Δ[0] : SSet.{w}).obj (op m)) :
    (realizationConstIso (Δ[0] : SSet.{w})).hom.app (op m)
      (generator unitDiagram.{w} u x) = x :=
  SSet.RealizationDiagonalGenerators.realizationConstIso_generator _ u x

example (X : SimplicialObject SSet.{w}) {m i : SimplexCategory} (u : m ⟶ i)
    (x : ((X ⊗ unitDiagram.{w}).obj (op i)).obj (op m)) :
    ((SSet.RealizationDiagonalGenerators.comparison X unitDiagram.{w} ≫
      (realization.obj X ◁ realizationUnitIso.{w}.hom) ≫
        (ρ_ (realization.obj X)).hom).app (op m)) (generator (X ⊗ unitDiagram.{w}) u x) =
      (realization.map (rightUnitMap X)).app (op m) (generator (X ⊗ unitDiagram.{w}) u x) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app
    (SSet.RealizationDiagonalGenerators.comparison_right_unit X) (op m)) _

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
    (rightUnitBridgeIso d tc sk cof_cof cof_triv hcof loc X).hom =
      (loc).map (realization.map ((q).app ((Q).obj X ⊗ (Q).obj unitDiagram.{w}) ≫
        ((Q).obj X ◁ (q).app unitDiagram.{w}))) ∧
    (chosenUnitIso d tc sk cof_cof cof_triv hcof loc).hom =
      (loc).map (realization.map ((q).app unitDiagram.{w}) ≫ realizationUnitIso.{w}.hom) :=
  ⟨rfl, rfl⟩

example (X : SimplicialObject SSet.{w}) :
    (rightUnitBridgeIso d tc sk cof_cof cof_triv hcof loc X).inv ≫
      onOriginal d tc sk cof_cof cof_triv hcof loc dl X unitDiagram.{w} ≫
      (loc).map (realization.obj ((Q).obj X) ◁ chosenUnitMap d) ≫
      (loc).map (ρ_ (realization.obj ((Q).obj X))).hom =
    (loc).map (realization.map (rightUnitMap ((Q).obj X))) :=
  localized_right_unit d tc sk cof_cof cof_triv hcof loc dl X

end NativeRealizationRightUnitTest
