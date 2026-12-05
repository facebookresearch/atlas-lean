/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SimplicialSet.DerivedNativeRealizationNaturality

/-!
# Two arbitrary original maps in the native localized comparison

Check the paired generator formula and the square in the canonical weak-equivalence localization.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

universe w wκ

open CategoryTheory Limits MorphismProperty Opposite MonoidalCategory HomotopicalAlgebra
open SSet.RealizationDiagonalGenerators (realization scalar)
open SSet.DerivedNativeRealizationTensor

namespace DerivedNativeRealizationNaturalityTest

variable [ModelCategory SSet.{w}]
  {κ : Cardinal.{wκ}} [Fact κ.IsRegular] [OrderBot κ.ord.ToType]
  (d : CofibrantGenerationData SSet.{w} κ)

local notation "R" => SimplicialObject.reedyStructure
local notation "Q" =>
  @CofibrantReplacementData.Q _ _ (ReedyModel.generatedModelCategory R d) (replacement d)
local notation "Gen" => TensorCoend.diagram (Functor.flip scalar) SSet.stdSimplex

/-- The paired injection action uses both chosen Q maps on the original coefficients. -/
theorem paired_generator {X X' Y Y' : SimplicialObject SSet.{w}}
    (f : X ⟶ X') (g : Y ⟶ Y') (j : SimplexCategory) :
    (coend.ι ((Gen).obj ((Q).obj X)) j ⊗ₘ coend.ι ((Gen).obj ((Q).obj Y)) j) ≫
        (realization.map ((Q).map f) ⊗ₘ realization.map ((Q).map g)) =
      (((scalar.obj (SSet.stdSimplex.obj j)).map (((Q).map f).app (op j)) ≫
          coend.ι ((Gen).obj ((Q).obj X')) j) ⊗ₘ
        ((scalar.obj (SSet.stdSimplex.obj j)).map (((Q).map g).app (op j)) ≫
          coend.ι ((Gen).obj ((Q).obj Y')) j)) :=
  comparison_target_map_ι d f g j

variable {U : SSet.{w}ᵒᵖ ⥤ SSet.{w} ⥤ SSet.{w}} (tc : scalar.{w} ⊣₂ U)
  {L : SSet.{w} → SSet.{w} ⥤ SSet.{w}ᵒᵖ} (sk : ∀ X, L X ⊣ U.flip.obj X)
  (cof_cof : ∀ ⦃K K' : SSet.{w}⦄ (k : K ⟶ K') ⦃A B : SSet.{w}⦄ (i : A ⟶ B),
    Mono k → cofibrations SSet.{w} i →
      cofibrations SSet.{w} (Functor.PushoutObjObj.ofHasPushout scalar k i).ι)
  (cof_triv : ∀ ⦃K K' : SSet.{w}⦄ (k : K ⟶ K') ⦃A B : SSet.{w}⦄ (i : A ⟶ B),
    Mono k → trivialCofibrations SSet.{w} i →
      trivialCofibrations SSet.{w} (Functor.PushoutObjObj.ofHasPushout scalar k i).ι)
  (hcof : cofibrations SSet.{w} = monomorphisms SSet.{w})

local notation "loc" => MorphismProperty.Q (weakEquivalences SSet)

example {X X' Y Y' : SimplicialObject SSet.{w}} (f : X ⟶ X') (g : Y ⟶ Y') :
    (loc).map (realization.map ((Q).map ((Q).map f ⊗ₘ (Q).map g))) ≫
        (localizedComparison d tc sk cof_cof cof_triv hcof loc X' Y').hom =
      (localizedComparison d tc sk cof_cof cof_triv hcof loc X Y).hom ≫
        (loc).map (realization.map ((Q).map f) ⊗ₘ realization.map ((Q).map g)) :=
  localizedComparison_naturality d tc sk cof_cof cof_triv hcof loc f g

end DerivedNativeRealizationNaturalityTest
