/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SimplicialSet.DerivedNativeRealizationBraided

/-!
# Braiding tests for the native chosen realization

Evaluate the point-set law on an arbitrary original coend generator. Then test both orientations
on arbitrary objects of the canonical localizations and retain the original realized unit counit.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

universe w wκ

open CategoryTheory Limits MorphismProperty Opposite MonoidalCategory BraidedCategory
open HomotopicalAlgebra
open CategoryTheory.Functor (LaxMonoidal)
open CategoryTheory.Functor.OplaxMonoidal (δ η)
open SSet.RealizationDiagonalGenerators
  (generator realization scalar unitDiagram realizationUnitIso)
open SSet.DerivedNativeRealizationTensor

namespace NativeRealizationBraidedTest

local notation "c" => SSet.RealizationDiagonalGenerators.comparison

/-- Check the unlocalized identity at any original weight, not only the identity weight. -/
theorem original_generator (X Y : SimplicialObject SSet.{w}) {m i : SimplexCategory}
    (u : m ⟶ i) (x : ((X ⊗ Y).obj (op i)).obj (op m)) :
    ((c X Y ≫ (β_ (realization.obj X) (realization.obj Y)).hom).app (op m))
        (generator (X ⊗ Y) u x) =
      ((realization.map (β_ X Y).hom ≫ c Y X).app (op m)) (generator (X ⊗ Y) u x) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app
    (SSet.RealizationDiagonalGenerators.comparison_braiding X Y) (op m)) _

variable [ModelCategory SSet.{w}]
  {κ : Cardinal.{wκ}} [Fact κ.IsRegular] [OrderBot κ.ord.ToType]
  (d : CofibrantGenerationData SSet.{w} κ)
  {U : SSet.{w}ᵒᵖ ⥤ SSet.{w} ⥤ SSet.{w}} (tc : scalar.{w} ⊣₂ U)
  {V : SSet.{w} → SSet.{w} ⥤ SSet.{w}ᵒᵖ} (sk : ∀ X, V X ⊣ U.flip.obj X)
  (cof_cof : ∀ ⦃K K' : SSet.{w}⦄ (k : K ⟶ K') ⦃A B : SSet.{w}⦄ (i : A ⟶ B),
    Mono k → cofibrations SSet.{w} i →
      cofibrations SSet.{w} (Functor.PushoutObjObj.ofHasPushout scalar k i).ι)
  (cof_triv : ∀ ⦃K K' : SSet.{w}⦄ (k : K ⟶ K') ⦃A B : SSet.{w}⦄ (i : A ⟶ B),
    Mono k → trivialCofibrations SSet.{w} i →
      trivialCofibrations SSet.{w} (Functor.PushoutObjObj.ofHasPushout scalar k i).ι)
  (hcof : cofibrations SSet.{w} = monomorphisms SSet.{w})

local notation "dl" => MorphismProperty.Q diagramWeak
local notation "loc" => MorphismProperty.Q (weakEquivalences SSet)
local notation "CL" => coefficientLocalization loc
local notation "DL" => tensorLocalization dl
local notation "G" => chosenRealizationLift tc cof_cof cof_triv loc d sk dl
local notation "hGB" => chosenRealizationLiftBraided tc cof_cof cof_triv hcof loc d sk dl
local notation "facQ" => chosenRealizationFac tc cof_cof cof_triv loc d sk dl
local notation "R" => SimplicialObject.reedyStructure
local notation "Q" =>
  @CofibrantReplacementData.Q _ _ (ReedyModel.generatedModelCategory R d) (replacement d)
local notation "q" =>
  @CofibrantReplacementData.q _ _ (ReedyModel.generatedModelCategory R d) (replacement d)

example :
    letI := diagramWeak_isMonoidal tc cof_cof cof_triv hcof
    letI := coefficientWeak_isMonoidal tc cof_cof cof_triv hcof
    letI := hGB
    ∀ A B : LocalizedDiagramTensor dl,
      (δ G A B ≫ (β_ ((G).obj A) ((G).obj B)).hom = (G).map (β_ A B).hom ≫ δ G B A) ∧
      (LaxMonoidal.μ G A B ≫ (G).map (β_ A B).hom =
        (β_ ((G).obj A) ((G).obj B)).hom ≫ LaxMonoidal.μ G B A) := by
  let _ := diagramWeak_isMonoidal tc cof_cof cof_triv hcof
  let _ := coefficientWeak_isMonoidal tc cof_cof cof_triv hcof
  intro A B
  exact ⟨chosenRealization_braiding tc cof_cof cof_triv hcof loc d sk dl A B,
    chosenRealization_lax_braiding tc cof_cof cof_triv hcof loc d sk dl A B⟩

example :
    letI := diagramWeak_isMonoidal tc cof_cof cof_triv hcof
    letI := coefficientWeak_isMonoidal tc cof_cof cof_triv hcof
    letI := hGB
    η G = (facQ).hom.app unitDiagram.{w} ≫
      (CL).map (realization.map ((q).app unitDiagram.{w}) ≫ realizationUnitIso.{w}.hom) := by
  let _ := diagramWeak_isMonoidal tc cof_cof cof_triv hcof
  let _ := coefficientWeak_isMonoidal tc cof_cof cof_triv hcof
  exact chosenRealization_unit_chart tc cof_cof cof_triv hcof loc d sk dl

example (X Y : SimplicialObject SSet.{w}) :
    letI := diagramWeak_isMonoidal tc cof_cof cof_triv hcof
    letI := coefficientWeak_isMonoidal tc cof_cof cof_triv hcof
    letI := hGB
    (G).map (diagramTensorChart dl X Y).inv ≫ δ G ((DL).obj X) ((DL).obj Y) ≫
      ((facQ).hom.app X ⊗ₘ (facQ).hom.app Y) ≫
      (coefficientTensorChart loc (realization.obj ((Q).obj X)) (realization.obj ((Q).obj Y))).hom =
    (facQ).hom.app (X ⊗ Y) ≫ (CL).map (realization.map ((q).app (X ⊗ Y))) ≫
      (binarySourceCounitIso tc cof_cof cof_triv hcof loc d sk X Y).inv ≫
      onOriginal d tc sk cof_cof cof_triv hcof (CL) (DL) X Y := by
  let _ := diagramWeak_isMonoidal tc cof_cof cof_triv hcof
  let _ := coefficientWeak_isMonoidal tc cof_cof cof_triv hcof
  exact chosenRealization_tensor_chart tc cof_cof cof_triv hcof loc d sk dl X Y

end NativeRealizationBraidedTest
