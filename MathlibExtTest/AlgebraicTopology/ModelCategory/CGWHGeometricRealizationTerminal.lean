/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SimplicialSet.CGWHGeometricRealizationTerminal

/-!
# Both terminal cones and the literal zero-simplex unit map on the canonical localizations

The image of the actual source cone under the unchanged chosen realization is limiting. Its
apex isomorphism is the realized original counit followed by the original map to `CGWH.point`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

universe u v wκ

open CategoryTheory Limits MorphismProperty MonoidalCategory HomotopicalAlgebra
open CategoryTheory.Functor.OplaxMonoidal (η)
open SSet.RealizationDiagonalGenerators (realization scalar unitDiagram realizationUnitIso)
open SSet.DerivedNativeRealizationTensor
open scoped Simplicial

namespace CGWHGeometricRealizationTerminalTest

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
local notation "Q" =>
  @CofibrantReplacementData.Q _ _ (ReedyModel.generatedModelCategory R d) (replacement d)
local notation "q" =>
  @CofibrantReplacementData.q _ _ (ReedyModel.generatedModelCategory R d) (replacement d)

local notation "cIso" =>
  chosenGeometricUnitConeIso hfib d tc sk cof_cof cof_triv hcof loc dl

/-- Both the literal zero-simplex cone and its actual geometric image are limiting. -/
theorem exact_terminal_cones :
    letI := diagramWeak_isMonoidal tc cof_cof cof_triv hcof
    let source := asEmptyCone ((DL).obj ((SimplicialObject.const _).obj (Δ[0] : SSet.{v})))
    Nonempty (IsLimit source) ∧ Nonempty (IsLimit ((G).mapCone source)) := by
  let _ := diagramWeak_isMonoidal tc cof_cof cof_triv hcof
  exact ⟨⟨nativeLocalizedUnitIsTerminal dl⟩,
    ⟨chosenGeometric_mapUnitConeIsLimit hfib d tc sk cof_cof cof_triv hcof loc dl⟩⟩

example (X : SimplicialObject SSet.{v}) :
    letI := diagramWeak_isMonoidal tc cof_cof cof_triv hcof
    (nativeLocalizedUnitIsTerminal dl).from ((DL).obj X) =
      (DL).map (CartesianMonoidalCategory.toUnit X ≫ diagramUnitIso.hom) := by
  let _ := diagramWeak_isMonoidal tc cof_cof cof_triv hcof
  rw [nativeLocalizedUnitIsTerminal_from, nativeUnitDiagramIsTerminal_from]

example :
    letI := diagramWeak_isMonoidal tc cof_cof cof_triv hcof
    letI := hGB
    (cIso).hom.hom = η G := rfl

example :
    letI := diagramWeak_isMonoidal tc cof_cof cof_triv hcof
    (cIso).hom.hom = (facQ).hom.app unitDiagram.{v} ≫
      (CL).map (SSet.toCGWH.{u, v}.map
        (realization.map ((q).app unitDiagram.{v}) ≫ realizationUnitIso.{v}.hom) ≫
          geometricUnitToPoint.{u, v}.hom) := by
  let _ := diagramWeak_isMonoidal tc cof_cof cof_triv hcof
  exact chosenGeometricUnitConeIso_hom hfib d tc sk cof_cof cof_triv hcof loc dl

example (X : SimplicialObject SSet.{v}) :
    letI := diagramWeak_isMonoidal tc cof_cof cof_triv hcof
    (G).map ((DL).map (CartesianMonoidalCategory.toUnit X ≫ diagramUnitIso.hom)) ≫
      (cIso).hom.hom = (facQ).hom.app X ≫
        (CL).map (CGWH.point_isTerminal.from
          (SSet.toCGWH.{u, v}.obj (realization.obj ((Q).obj X)))) := by
  let _ := diagramWeak_isMonoidal tc cof_cof cof_triv hcof
  rw [← nativeUnitDiagramIsTerminal_from, ← nativeLocalizedUnitIsTerminal_from]
  exact chosenGeometric_mapUnit_from hfib d tc sk cof_cof cof_triv hcof loc dl X

end CGWHGeometricRealizationTerminalTest
