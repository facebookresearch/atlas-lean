/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SimplicialSet.CGWHGeometricRealizationProduct

/-!
# Both actual localized product projections and their geometric images

Test the canonical source and target localizations, the binary fan built from literal projected
maps, and its image under the same chosen braided realization.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

universe u v wκ

open CategoryTheory Limits MorphismProperty MonoidalCategory BraidedCategory HomotopicalAlgebra
open CategoryTheory.Functor.OplaxMonoidal (δ η)
open SSet.RealizationDiagonalGenerators (realization scalar unitDiagram realizationUnitIso)
open SSet.DerivedNativeRealizationTensor
open scoped CGWH

namespace CGWHGeometricRealizationProductTest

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
local notation "CL" => CGWH.pointProductLocalization loc
local notation "DL" => tensorLocalization dl
local notation "G" => chosenGeometricRealizationLift hfib d tc sk cof_cof cof_triv hcof loc dl
local notation "hGM" => chosenGeometricRealizationMonoidal hfib d tc sk cof_cof cof_triv hcof loc dl
local notation "hGB" => chosenGeometricRealizationBraided hfib d tc sk cof_cof cof_triv hcof loc dl
local notation "facQ" => chosenGeometricRealizationFac hfib d tc sk cof_cof cof_triv hcof loc dl
local notation "R" => SimplicialObject.reedyStructure
local notation "q" =>
  @CofibrantReplacementData.q _ _ (ReedyModel.generatedModelCategory R d) (replacement d)

/-- On canonical localizations an actual source fan and its actual image are both limiting. -/
theorem exact_binary_fans :
    letI := diagramWeak_isMonoidal tc cof_cof cof_triv hcof
    ∀ A B : LocalizedDiagramTensor dl,
      let source := BinaryFan.mk ((nativeLocalizedDiagramFst dl).app (A, B))
        ((nativeLocalizedDiagramSnd dl).app (A, B))
      Nonempty (IsLimit source) ∧ Nonempty (IsLimit (source.map G)) := by
  let _ := diagramWeak_isMonoidal tc cof_cof cof_triv hcof
  intro A B
  exact ⟨⟨nativeLocalizedDiagramProductIsLimit dl A B⟩,
    ⟨chosenGeometric_nativeBinaryFanIsLimit hfib d tc sk cof_cof cof_triv hcof loc dl A B⟩⟩

example (X Y : SimplicialObject SSet.{v}) :
    letI := diagramWeak_isMonoidal tc cof_cof cof_triv hcof
    letI := hGB
    let A := (DL).obj X
    let B := (DL).obj Y
    ((G).map ((diagramTensorChart dl X Y).hom ≫
        (DL).map (CartesianMonoidalCategory.fst X Y)) =
      δ G A B ≫ CGWH.localizedPointProductTensorFst loc ((G).obj A) ((G).obj B)) ∧
    ((G).map ((diagramTensorChart dl X Y).hom ≫
        (DL).map (CartesianMonoidalCategory.snd X Y)) =
      δ G A B ≫ CGWH.localizedPointProductTensorSnd loc ((G).obj A) ((G).obj B)) := by
  let _ := diagramWeak_isMonoidal tc cof_cof cof_triv hcof
  have hp := nativeLocalizedDiagram_projections dl X Y
  constructor
  · rw [← hp.1]
    exact chosenGeometric_map_fst_onOriginal hfib d tc sk cof_cof cof_triv hcof loc dl X Y
  · rw [← hp.2]
    exact chosenGeometric_map_snd_onOriginal hfib d tc sk cof_cof cof_triv hcof loc dl X Y

example :
    letI := diagramWeak_isMonoidal tc cof_cof cof_triv hcof
    letI := hGB
    η G = (facQ).hom.app unitDiagram.{v} ≫
      (CL).map (SSet.toCGWH.{u, v}.map
        (realization.map ((q).app unitDiagram.{v}) ≫ realizationUnitIso.{v}.hom) ≫
          geometricUnitToPoint.{u, v}.hom) := by
  let _ := diagramWeak_isMonoidal tc cof_cof cof_triv hcof
  exact chosenGeometricRealization_unit_chart hfib d tc sk cof_cof cof_triv hcof loc dl

end CGWHGeometricRealizationProductTest
