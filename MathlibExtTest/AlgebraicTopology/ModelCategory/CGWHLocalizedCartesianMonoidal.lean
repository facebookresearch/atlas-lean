/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.Category.CGWH.LocalizedCartesianMonoidal
public import MathlibExt.AlgebraicTopology.SimplicialSet.CGWHGeometricRealizationBraided

/-!
# The canonical localized CGWH cartesian structure

Check the actual unit, terminal maps, both projection charts, and the unchanged coherent geometric
realization against the cartesian structure on the canonical weak localization.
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

namespace CGWHLocalizedCartesianMonoidalTest

namespace Cartesian

local notation "L" => MorphismProperty.Q CGWH.weakHomotopyEquivalences
local notation "E" => CGWH.LocalizedPointProductCategory L
local notation "CL" => CGWH.pointProductLocalization L
local notation "cart" => CGWH.localizedPointProductCartesian L

/-- The unit object and its arrows are the original point and original terminal maps. -/
theorem exact_terminal_map (X : CGWH.{u, v}) :
    letI := cart
    CartesianMonoidalCategory.toUnit ((CL).obj X) =
      (CL).map (CGWH.point_isTerminal.from X) :=
  CGWH.localizedPointIsTerminal_from CL X

example (A B : E) :
    letI := cart
    IsLimit (BinaryFan.mk (CartesianMonoidalCategory.fst A B)
      (CartesianMonoidalCategory.snd A B)) :=
  (cart).tensorProductIsBinaryProduct A B

example (X Y : CGWH.{u, v}) :
    letI := cart
    (CartesianMonoidalCategory.fst ((CL).obj X) ((CL).obj Y) =
      (CGWH.localizedPointProductChart L X Y).hom ≫ (CL).map Limits.prod.fst) ∧
    (CartesianMonoidalCategory.snd ((CL).obj X) ((CL).obj Y) =
      (CGWH.localizedPointProductChart L X Y).hom ≫ (CL).map Limits.prod.snd) :=
  CGWH.localizedPointProductCartesian_projections L X Y

example : (cart).toMonoidalCategory = (inferInstance : MonoidalCategory E) := rfl

example :
    letI := cart
    CGWH.instBraidedLocalizedPointProduct L =
      (BraidedCategory.ofCartesianMonoidalCategory : BraidedCategory E) :=
  CGWH.localizedPointProductCartesian_braiding L

end Cartesian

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

/-- Installing the cartesian refinement leaves the existing braided realization unchanged. -/
theorem exact_realization_braiding :
    letI := diagramWeak_isMonoidal tc cof_cof cof_triv hcof
    letI := CGWH.localizedPointProductCartesian loc
    letI := CGWH.instBraidedLocalizedPointProduct loc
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
    letI := CGWH.localizedPointProductCartesian loc
    letI := hGM
    η G = (facQ).hom.app unitDiagram.{v} ≫
      (CL).map (SSet.toCGWH.{u, v}.map
        (realization.map ((q).app unitDiagram.{v}) ≫ realizationUnitIso.{v}.hom) ≫
          geometricUnitToPoint.{u, v}.hom) := by
  let _ := diagramWeak_isMonoidal tc cof_cof cof_triv hcof
  exact chosenGeometricRealization_unit_chart hfib d tc sk cof_cof cof_triv hcof loc dl

end CGWHLocalizedCartesianMonoidalTest
