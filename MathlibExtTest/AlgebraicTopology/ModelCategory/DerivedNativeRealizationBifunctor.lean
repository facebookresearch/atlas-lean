/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SimplicialSet.DerivedNativeRealizationBifunctor

/-!
# The native realization comparison in the canonical product localization

Test the exact two-input weak classes, the chosen realization composites, and the comparison's
value on an original pair of bisimplicial sets.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

universe w wκ

open CategoryTheory Limits MorphismProperty MonoidalCategory HomotopicalAlgebra
open SSet.RealizationDiagonalGenerators (realization scalar)
open SSet.DerivedNativeRealizationTensor
open scoped CategoryTheory.Prod

namespace DerivedNativeRealizationBifunctorTest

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

include tc sk cof_cof cof_triv hcof in
/-- Both original maps are inverted by both composites, with no localization on their inputs yet. -/
theorem invertOriginalMaps {X X' Y Y' : SimplicialObject SSet.{w}} (f : X ⟶ X') (g : Y ⟶ Y')
    (hf : diagramWeak f) (hg : diagramWeak g) :
    IsIso ((sourceComposite d loc).map ((f, g) : (X, Y) ⟶ (X', Y'))) ∧
      IsIso ((targetComposite d loc).map ((f, g) : (X, Y) ⟶ (X', Y'))) :=
  ⟨sourceComposite_inverts d tc sk cof_cof cof_triv hcof loc
      ((f, g) : (X, Y) ⟶ (X', Y')) ⟨hf, hg⟩,
    targetComposite_inverts d tc sk cof_cof cof_triv hcof loc
      ((f, g) : (X, Y) ⟶ (X', Y')) ⟨hf, hg⟩⟩

example (X Y : SimplicialObject SSet.{w}) :
    (descendedComparison d tc sk cof_cof cof_triv hcof loc dl).hom.app
        ((dl).obj X, (dl).obj Y) =
      (Localization.fac (sourceComposite d loc)
        (sourceComposite_inverts d tc sk cof_cof cof_triv hcof loc) ((dl).prod dl)).hom.app (X, Y) ≫
      (loc).map (realization.map ((q).app ((Q).obj X ⊗ (Q).obj Y))) ≫
      (loc).map (SSet.RealizationDiagonalGenerators.comparison ((Q).obj X) ((Q).obj Y)) ≫
        (Localization.fac (targetComposite d loc)
          (targetComposite_inverts d tc sk cof_cof cof_triv hcof loc)
          ((dl).prod dl)).inv.app (X, Y) := by
  rw [descendedComparison_hom_app]
  change _ ≫ (loc).map (comparison d X Y) ≫ _ = _
  rw [comparison, Functor.map_comp]
  exact congrArg (fun h => _ ≫ h) (Category.assoc _ _ _)

end DerivedNativeRealizationBifunctorTest
