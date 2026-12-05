/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SimplicialSet.DerivedNativeRealizationMonoidal

/-!
# The chosen realization on the canonical native localizations

The coherence tests quantify over arbitrary localized objects. The chart tests pin the
forward coend comparison and the actual counits on the original objects.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

universe w wκ

open CategoryTheory Limits MorphismProperty MonoidalCategory HomotopicalAlgebra
open CategoryTheory.Functor.OplaxMonoidal (δ η)
open SSet.RealizationDiagonalGenerators (realization scalar unitDiagram realizationUnitIso)
open SSet.DerivedNativeRealizationTensor

namespace NativeRealizationMonoidalTest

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
local notation "DL" => tensorLocalization dl
local notation "CL" => coefficientLocalization loc
local notation "G" => chosenRealizationLift tc cof_cof cof_triv loc d sk dl
local notation "hGM" => chosenRealizationLiftMonoidal tc cof_cof cof_triv hcof loc d sk dl
local notation "facQ" => chosenRealizationFac tc cof_cof cof_triv loc d sk dl
local notation "R" => SimplicialObject.reedyStructure
local notation "Q" =>
  @CofibrantReplacementData.Q _ _ (ReedyModel.generatedModelCategory R d) (replacement d)
local notation "q" =>
  @CofibrantReplacementData.q _ _ (ReedyModel.generatedModelCategory R d) (replacement d)

/-- Associativity and both unitors for genuinely arbitrary objects of the canonical localization. -/
theorem arbitrary_objects :
    letI := diagramWeak_isMonoidal tc cof_cof cof_triv hcof
    letI := coefficientWeak_isMonoidal tc cof_cof cof_triv hcof
    letI := hGM
    ∀ A B C : LocalizedDiagramTensor dl,
      (δ G (A ⊗ B) C ≫ (δ G A B ▷ (G).obj C) ≫ (α_ ((G).obj A) ((G).obj B) ((G).obj C)).hom =
        (G).map (α_ A B C).hom ≫ δ G A (B ⊗ C) ≫ ((G).obj A ◁ δ G B C)) ∧
      (δ G (𝟙_ _) A ≫ (η G ▷ (G).obj A) ≫ (λ_ ((G).obj A)).hom = (G).map (λ_ A).hom) ∧
      (δ G A (𝟙_ _) ≫ ((G).obj A ◁ η G) ≫ (ρ_ ((G).obj A)).hom = (G).map (ρ_ A).hom) := by
  let _ := diagramWeak_isMonoidal tc cof_cof cof_triv hcof
  let _ := coefficientWeak_isMonoidal tc cof_cof cof_triv hcof
  intro A B C
  exact ⟨chosenRealization_associativity tc cof_cof cof_triv hcof loc d sk dl A B C,
    chosenRealization_unitors tc cof_cof cof_triv hcof loc d sk dl A⟩

example :
    letI := diagramWeak_isMonoidal tc cof_cof cof_triv hcof
    letI := coefficientWeak_isMonoidal tc cof_cof cof_triv hcof
    letI := hGM
    η G = (facQ).hom.app unitDiagram.{w} ≫
      (CL).map (realization.map ((q).app unitDiagram.{w}) ≫ realizationUnitIso.{w}.hom) := by
  let _ := diagramWeak_isMonoidal tc cof_cof cof_triv hcof
  let _ := coefficientWeak_isMonoidal tc cof_cof cof_triv hcof
  exact chosenRealization_unit_chart tc cof_cof cof_triv hcof loc d sk dl

example (X Y : SimplicialObject SSet.{w}) :
    letI := diagramWeak_isMonoidal tc cof_cof cof_triv hcof
    letI := coefficientWeak_isMonoidal tc cof_cof cof_triv hcof
    letI := hGM
    (G).map (diagramTensorChart dl X Y).inv ≫ δ G ((DL).obj X) ((DL).obj Y) ≫
      ((facQ).hom.app X ⊗ₘ (facQ).hom.app Y) ≫
      (coefficientTensorChart loc (realization.obj ((Q).obj X)) (realization.obj ((Q).obj Y))).hom =
    (facQ).hom.app (X ⊗ Y) ≫ (CL).map (realization.map ((q).app (X ⊗ Y))) ≫
      (binarySourceCounitIso tc cof_cof cof_triv hcof loc d sk X Y).inv ≫
      onOriginal d tc sk cof_cof cof_triv hcof (CL) (DL) X Y := by
  let _ := diagramWeak_isMonoidal tc cof_cof cof_triv hcof
  let _ := coefficientWeak_isMonoidal tc cof_cof cof_triv hcof
  exact chosenRealization_tensor_chart tc cof_cof cof_triv hcof loc d sk dl X Y

example (X Y : SimplicialObject SSet.{w}) :
    letI := coefficientWeak_isMonoidal tc cof_cof cof_triv hcof
    (binarySourceCounitIso tc cof_cof cof_triv hcof loc d sk X Y).hom =
      (CL).map (realization.map ((q).app ((Q).obj X ⊗ (Q).obj Y) ≫
        ((q).app X ⊗ₘ (q).app Y))) := rfl

end NativeRealizationMonoidalTest
