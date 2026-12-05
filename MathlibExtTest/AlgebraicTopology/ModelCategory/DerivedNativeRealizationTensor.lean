/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SimplicialSet.DerivedNativeRealizationTensor

/-!
# The generated replacement comparison for native simplicial sets

Check the actual latching corner and the original replacement counit in the localized map.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

universe w wκ

open CategoryTheory Limits MorphismProperty MonoidalCategory HomotopicalAlgebra
open SSet.RealizationDiagonalGenerators (realization scalar comparisonIso)
open SSet.DerivedNativeRealizationTensor

namespace DerivedNativeRealizationTensorTest

variable [ModelCategory SSet.{w}]
  {κ : Cardinal.{wκ}} [Fact κ.IsRegular] [OrderBot κ.ord.ToType]
  (d : CofibrantGenerationData SSet.{w} κ)
  (hcof : cofibrations SSet.{w} = monomorphisms SSet.{w})

local notation "R" => SimplicialObject.reedyStructure
local notation "Q" =>
  @CofibrantReplacementData.Q _ _ (ReedyModel.generatedModelCategory R d) (replacement d)
local notation "q" =>
  @CofibrantReplacementData.q _ _ (ReedyModel.generatedModelCategory R d) (replacement d)

include hcof in
/-- The actual initial-source latching corner of the tensor is a cofibration. -/
theorem chosen_tensor_latching (X Y : SimplicialObject SSet.{w}) (j : SimplexCategoryᵒᵖ) :
    cofibrations SSet.{w}
      (ReedyStructure.latchingCorner R (initial.to ((Q).obj X ⊗ (Q).obj Y)) j) :=
  tensor_replacements_latching_cofibration d hcof X Y j

variable {U : SSet.{w}ᵒᵖ ⥤ SSet.{w} ⥤ SSet.{w}} (tc : scalar.{w} ⊣₂ U)
  {L : SSet.{w} → SSet.{w} ⥤ SSet.{w}ᵒᵖ} (sk : ∀ X, L X ⊣ U.flip.obj X)
  (cof_cof : ∀ ⦃K K' : SSet.{w}⦄ (k : K ⟶ K') ⦃A B : SSet.{w}⦄ (i : A ⟶ B),
    Mono k → cofibrations SSet.{w} i →
      cofibrations SSet.{w} (Functor.PushoutObjObj.ofHasPushout scalar k i).ι)
  (cof_triv : ∀ ⦃K K' : SSet.{w}⦄ (k : K ⟶ K') ⦃A B : SSet.{w}⦄ (i : A ⟶ B),
    Mono k → trivialCofibrations SSet.{w} i →
      trivialCofibrations SSet.{w} (Functor.PushoutObjObj.ofHasPushout scalar k i).ι)

local notation "loc" => MorphismProperty.Q (weakEquivalences SSet)

example (X : SimplicialObject SSet.{w}) : IsCofibrant (realization.obj ((Q).obj X)) :=
  realized_replacement_cofibrant d tc sk cof_cof cof_triv X

example (X Y : SimplicialObject SSet.{w}) :
    WeakEquivalence (comparison d X Y) :=
  comparison_weak d tc sk cof_cof cof_triv hcof X Y

example (X Y : SimplicialObject SSet.{w}) :
    (localizedComparison d tc sk cof_cof cof_triv hcof loc X Y).hom =
      (loc).map (realization.map ((q).app ((Q).obj X ⊗ (Q).obj Y))) ≫
        (loc).map (comparisonIso ((Q).obj X) ((Q).obj Y)).hom :=
  localizedComparison_hom d tc sk cof_cof cof_triv hcof loc X Y

end DerivedNativeRealizationTensorTest
