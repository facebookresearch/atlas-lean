/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SimplicialSet.CGWHGeometricRealizationFiniteProducts

/-!
# Finite products and the unchanged comparisons on the canonical localizations

The exact finite-product theorem supplies preservation for a discrete three-object diagram.
The two-input and empty-product comparisons still read back the original chosen counit maps.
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

namespace CGWHGeometricRealizationFiniteProductsTest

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

local notation "srcCart" => nativeLocalizedDiagramCartesian dl
local notation "tgtCart" => CGWH.localizedPointProductCartesian loc

/-- The exact finite-product theorem preserves a cone over three objects. -/
theorem exact_three_factor_cone :
    letI := diagramWeak_isMonoidal tc cof_cof cof_triv hcof
    ∀ (A : Fin 3 → LocalizedDiagramTensor dl) (c : Cone (Discrete.functor A)),
      IsLimit c → Nonempty (IsLimit ((G).mapCone c)) := by
  let _ := diagramWeak_isMonoidal tc cof_cof cof_triv hcof
  intro A c hc
  let _ := chosenGeometric_preservesFiniteProducts hfib d tc sk cof_cof cof_triv hcof loc dl
  exact ⟨isLimitOfPreserves G hc⟩

example :
    letI := diagramWeak_isMonoidal tc cof_cof cof_triv hcof
    letI := srcCart
    letI := tgtCart
    ∀ A B : LocalizedDiagramTensor dl,
      CartesianMonoidalCategory.prodComparison G A B =
        (sourceLink).hom.app (A, B) ≫ (desc).hom.app (A, B) ≫ (targetLink).inv.app (A, B) := by
  let _ := diagramWeak_isMonoidal tc cof_cof cof_triv hcof
  intro A B
  have h := chosenGeometric_cartesian_prodComparison hfib d tc sk cof_cof cof_triv hcof loc dl A B
  exact h.trans (NatTrans.congr_app
      (chosenGeometricCotensorator_eq_descended hfib d tc sk cof_cof cof_triv hcof loc dl) (A, B))

example :
    letI := diagramWeak_isMonoidal tc cof_cof cof_triv hcof
    letI := srcCart
    letI := tgtCart
    CartesianMonoidalCategory.terminalComparison G = (facQ).hom.app unitDiagram.{v} ≫
      (CL).map (SSet.toCGWH.{u, v}.map
        (realization.map ((q).app unitDiagram.{v}) ≫ realizationUnitIso.{v}.hom) ≫
          geometricUnitToPoint.{u, v}.hom) := by
  let _ := diagramWeak_isMonoidal tc cof_cof cof_triv hcof
  have h := chosenGeometric_cartesian_terminalComparison hfib d tc sk cof_cof cof_triv hcof loc dl
  exact h.trans (chosenGeometricRealization_unit_chart hfib d tc sk cof_cof cof_triv hcof loc dl)

end CGWHGeometricRealizationFiniteProductsTest
