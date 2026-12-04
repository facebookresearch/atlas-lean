/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SimplicialSet.DerivedNativeRealizationAssociativity

/-!
# Native associativity in the canonical weak-equivalence localization

Test three varying diagrams, including the counit bridges and the original charts for the
specified descended binary comparison.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

universe w wκ

open CategoryTheory Limits MorphismProperty Opposite MonoidalCategory HomotopicalAlgebra
open SSet.RealizationDiagonalGenerators (generator realization scalar)
open SSet.DerivedNativeRealizationTensor

namespace NativeRealizationAssociativityTest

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

/-- The two inverses used in the triple law invert the literal outer and inner q-maps. -/
theorem bridges_keep_counits (A B C : SimplicialObject SSet.{w}) :
    (leftBridgeIso d tc sk cof_cof cof_triv hcof loc A B C).hom =
      (loc).map (realization.map ((q).app ((Q).obj (A ⊗ B) ⊗ C) ≫ ((q).app (A ⊗ B) ▷ C))) ∧
    (rightBridgeIso d tc sk cof_cof cof_triv hcof loc A B C).hom =
      (loc).map (realization.map ((q).app (A ⊗ (Q).obj (B ⊗ C)) ≫ (A ◁ (q).app (B ⊗ C)))) :=
  ⟨rfl, rfl⟩

example (X Y Z : SimplicialObject SSet.{w}) :
    let A := (Q).obj X
    let B := (Q).obj Y
    let C := (Q).obj Z
    (leftBridgeIso d tc sk cof_cof cof_triv hcof loc A B C).inv ≫
      onOriginal d tc sk cof_cof cof_triv hcof loc dl (A ⊗ B) Z ≫
      (loc).map (comparison d X Y ▷ realization.obj C) ≫
      (loc).map (α_ (realization.obj A) (realization.obj B) (realization.obj C)).hom =
    (loc).map (realization.map (α_ A B C).hom) ≫
      (rightBridgeIso d tc sk cof_cof cof_triv hcof loc A B C).inv ≫
      onOriginal d tc sk cof_cof cof_triv hcof loc dl X (B ⊗ C) ≫
      (loc).map (realization.obj A ◁ comparison d Y Z) :=
  triple_associativity d tc sk cof_cof cof_triv hcof loc dl X Y Z

-- Even at a nonidentity original weight, both routes agree on the same coend generator.
example (A B C : SimplicialObject SSet.{w}) {m i : SimplexCategory} (u : m ⟶ i)
    (x : (((A ⊗ B) ⊗ C).obj (op i)).obj (op m)) :
    ((SSet.RealizationDiagonalGenerators.comparison (A ⊗ B) C ≫
      (SSet.RealizationDiagonalGenerators.comparison A B ▷ realization.obj C) ≫
      (α_ (realization.obj A) (realization.obj B) (realization.obj C)).hom).app (op m))
        (generator ((A ⊗ B) ⊗ C) u x) =
    ((realization.map (α_ A B C).hom ≫ SSet.RealizationDiagonalGenerators.comparison A (B ⊗ C) ≫
      (realization.obj A ◁ SSet.RealizationDiagonalGenerators.comparison B C)).app (op m))
        (generator ((A ⊗ B) ⊗ C) u x) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app
    (SSet.RealizationDiagonalGenerators.comparison_associativity A B C) (op m)) _

end NativeRealizationAssociativityTest
