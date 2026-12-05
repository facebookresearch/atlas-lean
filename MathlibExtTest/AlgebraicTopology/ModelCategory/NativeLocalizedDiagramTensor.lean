/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SimplicialSet.NativeLocalizedDiagramTensor

/-!
# The native tensor in the canonical diagram localization

Construct the tensor stability instance from the scalar laws, and check the maps of the
associator, braiding, unitors and generated counits on original diagrams.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

universe w wκ

open CategoryTheory Limits MorphismProperty MonoidalCategory BraidedCategory HomotopicalAlgebra
open SSet.RealizationDiagonalGenerators (realization scalar unitDiagram leftUnitMap rightUnitMap)
open SSet.DerivedNativeRealizationTensor

namespace NativeLocalizedDiagramTensorTest

variable [ModelCategory SSet.{w}]
  {U : SSet.{w}ᵒᵖ ⥤ SSet.{w} ⥤ SSet.{w}} (tc : scalar.{w} ⊣₂ U)
  (cof_cof : ∀ ⦃K K' : SSet.{w}⦄ (k : K ⟶ K') ⦃A B : SSet.{w}⦄ (i : A ⟶ B),
    Mono k → cofibrations SSet.{w} i →
      cofibrations SSet.{w} (Functor.PushoutObjObj.ofHasPushout scalar k i).ι)
  (cof_triv : ∀ ⦃K K' : SSet.{w}⦄ (k : K ⟶ K') ⦃A B : SSet.{w}⦄ (i : A ⟶ B),
    Mono k → trivialCofibrations SSet.{w} i →
      trivialCofibrations SSet.{w} (Functor.PushoutObjObj.ofHasPushout scalar k i).ι)
  (hcof : cofibrations SSet.{w} = monomorphisms SSet.{w})

local notation "dl" => MorphismProperty.Q diagramWeak

include tc cof_cof cof_triv hcof in
/-- Stability is proved on the original maps and not only on their replacements. -/
theorem tensor_original_weak_maps {X X' Y Y' : SimplicialObject SSet.{w}} (f : X ⟶ X')
    (g : Y ⟶ Y') (hf : diagramWeak f) (hg : diagramWeak g) :
    diagramWeak (f ⊗ₘ g) :=
  diagram_tensor_mem_weak tc cof_cof cof_triv hcof f g hf hg

example (X Y Z : SimplicialObject SSet.{w}) :
    letI := diagramWeak_isMonoidal tc cof_cof cof_triv hcof
    let L := tensorLocalization dl
    let m := diagramTensorChart dl
    (α_ (L.obj X) (L.obj Y) (L.obj Z)).hom =
      ((m X Y).hom ⊗ₘ 𝟙 _) ≫ (m (X ⊗ Y) Z).hom ≫ L.map (α_ X Y Z).hom ≫
        (m X (Y ⊗ Z)).inv ≫ (𝟙 _ ⊗ₘ (m Y Z).inv) := by
  let _ := diagramWeak_isMonoidal tc cof_cof cof_triv hcof
  exact localized_diagram_associator dl X Y Z

example (X Y : SimplicialObject SSet.{w}) :
    letI := diagramWeak_isMonoidal tc cof_cof cof_triv hcof
    let L := tensorLocalization dl
    let m := diagramTensorChart dl
    (β_ (L.obj X) (L.obj Y)).hom = (m X Y).hom ≫ L.map (β_ X Y).hom ≫ (m Y X).inv := by
  let _ := diagramWeak_isMonoidal tc cof_cof cof_triv hcof
  exact localized_diagram_braiding dl X Y

example (X : SimplicialObject SSet.{w}) :
    letI := diagramWeak_isMonoidal tc cof_cof cof_triv hcof
    let L := tensorLocalization dl
    let m := diagramTensorChart dl
    (λ_ (L.obj X)).hom = (m unitDiagram X).hom ≫ L.map (leftUnitMap X) ∧
      (ρ_ (L.obj X)).hom = (m X unitDiagram).hom ≫ L.map (rightUnitMap X) := by
  let _ := diagramWeak_isMonoidal tc cof_cof cof_triv hcof
  exact ⟨localized_diagram_leftUnitor dl X, localized_diagram_rightUnitor dl X⟩

variable {κ : Cardinal.{wκ}} [Fact κ.IsRegular] [OrderBot κ.ord.ToType]
  (d : CofibrantGenerationData SSet.{w} κ)

local notation "R" => SimplicialObject.reedyStructure
local notation "Q" =>
  @CofibrantReplacementData.Q _ _ (ReedyModel.generatedModelCategory R d) (replacement d)
local notation "q" =>
  @CofibrantReplacementData.q _ _ (ReedyModel.generatedModelCategory R d) (replacement d)

example (X Y : SimplicialObject SSet.{w}) :
    letI := diagramWeak_isMonoidal tc cof_cof cof_triv hcof
    let L := tensorLocalization dl
    let m := diagramTensorChart dl
    (L.map ((q).app X) ⊗ₘ L.map ((q).app Y)) ≫ (m X Y).hom =
      (m ((Q).obj X) ((Q).obj Y)).hom ≫ L.map ((q).app X ⊗ₘ (q).app Y) := by
  let _ := diagramWeak_isMonoidal tc cof_cof cof_triv hcof
  exact tensorCounit_chart dl d X Y

example (X Y : SimplicialObject SSet.{w}) :
    comparison d X Y ≫ (realization.map ((q).app X) ⊗ₘ realization.map ((q).app Y)) =
      realization.map ((q).app ((Q).obj X ⊗ (Q).obj Y) ≫ ((q).app X ⊗ₘ (q).app Y)) ≫
        SSet.RealizationDiagonalGenerators.comparison X Y :=
  chosenComparison_counit_square d X Y

variable {V : SSet.{w} → SSet.{w} ⥤ SSet.{w}ᵒᵖ} (sk : ∀ X, V X ⊣ U.flip.obj X)

local notation "loc" => MorphismProperty.Q (weakEquivalences SSet)

example (X Y : SimplicialObject SSet.{w}) :
    onOriginal d tc sk cof_cof cof_triv hcof loc dl X Y ≫
      (loc).map (realization.map ((q).app X) ⊗ₘ realization.map ((q).app Y)) =
    (loc).map (realization.map ((q).app ((Q).obj X ⊗ (Q).obj Y) ≫ ((q).app X ⊗ₘ (q).app Y))) ≫
      (loc).map (SSet.RealizationDiagonalGenerators.comparison X Y) :=
  descendedComparison_counit_square d tc sk cof_cof cof_triv hcof dl loc X Y

end NativeLocalizedDiagramTensorTest
