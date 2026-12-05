/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SimplicialSet.CGWHGeometricRealizationBraided

/-!
# The actual chosen geometric braiding on the canonical localizations

Test the two orientations on arbitrary localized objects, with the two descended comparisons,
the original constant zero simplex, and the two original product projections.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

universe u v wκ

open CategoryTheory Limits MorphismProperty MonoidalCategory BraidedCategory HomotopicalAlgebra
open CategoryTheory.Functor.OplaxMonoidal (δ η)
open CategoryTheory.Functor.LaxMonoidal (μ)
open SSet.RealizationDiagonalGenerators (realization scalar unitDiagram realizationUnitIso)
open SSet.DerivedNativeRealizationTensor
open scoped CGWH

namespace CGWHGeometricRealizationBraidedTest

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
local notation "facQ" => chosenGeometricRealizationFac hfib d tc sk cof_cof cof_triv hcof loc dl
local notation "R" => SimplicialObject.reedyStructure
local notation "Q" =>
  @CofibrantReplacementData.Q _ _ (ReedyModel.generatedModelCategory R d) (replacement d)
local notation "q" =>
  @CofibrantReplacementData.q _ _ (ReedyModel.generatedModelCategory R d) (replacement d)
local notation "sourceLink" => chosenGeometricSourceLink hfib d tc sk cof_cof cof_triv hcof loc dl
local notation "targetLink" => chosenGeometricTargetLink hfib d tc sk cof_cof cof_triv hcof loc dl
local notation "desc" => descendedGeometricComparison hfib d tc sk cof_cof cof_triv hcof CL DL

local notation "hGB" => chosenGeometricRealizationBraided hfib d tc sk cof_cof cof_triv hcof loc dl

example :
    letI := diagramWeak_isMonoidal tc cof_cof cof_triv hcof
    (hGB).toMonoidal = hGM := rfl

/-- The imported braided instance preserves braiding on arbitrary localized objects. -/
theorem exact_map_braiding :
    letI := diagramWeak_isMonoidal tc cof_cof cof_triv hcof
    letI := hGB
    ∀ A B : LocalizedDiagramTensor dl,
      (G).map (β_ A B).hom =
        δ G A B ≫ (β_ ((G).obj A) ((G).obj B)).hom ≫ μ G B A := by
  let _ := diagramWeak_isMonoidal tc cof_cof cof_triv hcof
  let _ := hGB
  intro A B
  exact Functor.map_braiding G A B

example :
    letI := diagramWeak_isMonoidal tc cof_cof cof_triv hcof
    letI := hGB
    ∀ A B : LocalizedDiagramTensor dl,
      μ G A B ≫ (G).map (β_ A B).hom =
        (β_ ((G).obj A) ((G).obj B)).hom ≫
          (targetLink).hom.app (B, A) ≫ (desc).inv.app (B, A) ≫ (sourceLink).inv.app (B, A) := by
  let _ := diagramWeak_isMonoidal tc cof_cof cof_triv hcof
  let _ := hGB
  intro A B
  rw [← chosenGeometricTensorator_eq_descended hfib d tc sk cof_cof cof_triv hcof loc dl B A]
  exact Functor.Braided.braided A B

example (X Y : SimplicialObject SSet.{v}) :
    letI := diagramWeak_isMonoidal tc cof_cof cof_triv hcof
    letI := hGB
    let s := geometricUnarySourceFac hfib d tc sk cof_cof cof_triv hcof loc dl
    let t := geometricUnaryTargetFac hfib d tc sk cof_cof cof_triv hcof loc dl
    let e := localizedGeometricComparison hfib d tc sk cof_cof cof_triv hcof CL X Y
    (δ G ((DL).obj X) ((DL).obj Y) ≫ t.hom.app (X, Y) ≫ (CL).map Limits.prod.fst =
      s.hom.app (X, Y) ≫ e.hom ≫ (CL).map Limits.prod.fst) ∧
    (δ G ((DL).obj X) ((DL).obj Y) ≫ t.hom.app (X, Y) ≫ (CL).map Limits.prod.snd =
      s.hom.app (X, Y) ≫ e.hom ≫ (CL).map Limits.prod.snd) := by
  let _ := diagramWeak_isMonoidal tc cof_cof cof_triv hcof
  exact chosenGeometricCotensorator_projections hfib d tc sk cof_cof cof_triv hcof loc dl X Y

example :
    letI := diagramWeak_isMonoidal tc cof_cof cof_triv hcof
    letI := hGB
    η G = (facQ).hom.app unitDiagram.{v} ≫
      (CL).map (SSet.toCGWH.{u, v}.map
        (realization.map ((q).app unitDiagram.{v}) ≫ realizationUnitIso.{v}.hom) ≫
          geometricUnitToPoint.{u, v}.hom) := by
  let _ := diagramWeak_isMonoidal tc cof_cof cof_triv hcof
  exact chosenGeometricRealization_unit_chart hfib d tc sk cof_cof cof_triv hcof loc dl

end CGWHGeometricRealizationBraidedTest
