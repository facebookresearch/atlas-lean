/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SimplicialSet.CGWHChosenRealizationComparison

/-!
# The original chosen counit in the canonical native CGWH localization

Use the actual generated Reedy counit and the original weight and product projections.
The coefficient input identifies fibrations, not preservation by geometric realization.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

universe u v wκ

open CategoryTheory Limits MorphismProperty Opposite MonoidalCategory HomotopicalAlgebra
open SSet.RealizationDiagonalGenerators (realization scalar geometricComparison geometricGenerator)
open SSet.DerivedNativeRealizationTensor

namespace CGWHChosenRealizationComparisonTest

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
local notation "R" => SimplicialObject.reedyStructure
local notation "Q" =>
  @CofibrantReplacementData.Q _ _ (ReedyModel.generatedModelCategory R d) (replacement d)
local notation "q" =>
  @CofibrantReplacementData.q _ _ (ReedyModel.generatedModelCategory R d) (replacement d)

include hfib tc sk cof_cof cof_triv hcof in
/-- The counit itself lies in the selected CGWH weak class before localization. -/
theorem chosen_counit_mem_original_weak_class (X Y : SimplicialObject SSet.{v}) :
    CGWH.weakHomotopyEquivalences.{u, v}
      (SSet.toCGWH.{u, v}.map (realization.map ((q).app ((Q).obj X ⊗ (Q).obj Y)))) :=
  geometricCounit_weak hfib d tc sk cof_cof cof_triv hcof ((Q).obj X ⊗ (Q).obj Y)

example (X Y : SimplicialObject SSet.{v}) :
    (localizedGeometricComparison hfib d tc sk cof_cof cof_triv hcof loc X Y).hom =
      (loc).map (SSet.toCGWH.{u, v}.map (realization.map ((q).app ((Q).obj X ⊗ (Q).obj Y)))) ≫
        (loc).map (geometricComparison ((Q).obj X) ((Q).obj Y)).hom :=
  localizedGeometricComparison_hom hfib d tc sk cof_cof cof_triv hcof loc X Y

example (X Y : SimplicialObject SSet.{v}) (i : SimplexCategory) :
    (loc).map (geometricGenerator ((Q).obj X ⊗ (Q).obj Y) i) ≫
      (localizedGeometricCounit hfib d tc sk cof_cof cof_triv hcof loc
        ((Q).obj X ⊗ (Q).obj Y)).inv ≫
      (localizedGeometricComparison hfib d tc sk cof_cof cof_triv hcof loc X Y).hom ≫
      (loc).map Limits.prod.fst =
    (loc).map (Limits.prod.map (𝟙 (SSet.toCGWH.{u, v}.obj (SSet.stdSimplex.obj i)))
      (SSet.toCGWH.map
        (CartesianMonoidalCategory.fst (((Q).obj X).obj (op i)) (((Q).obj Y).obj (op i)))) ≫
        geometricGenerator ((Q).obj X) i) :=
  localizedGeometricComparison_generator_fst hfib d tc sk cof_cof cof_triv hcof loc X Y i

example (X Y : SimplicialObject SSet.{v}) (i : SimplexCategory) :
    (loc).map (geometricGenerator ((Q).obj X ⊗ (Q).obj Y) i) ≫
      (localizedGeometricCounit hfib d tc sk cof_cof cof_triv hcof loc
        ((Q).obj X ⊗ (Q).obj Y)).inv ≫
      (localizedGeometricComparison hfib d tc sk cof_cof cof_triv hcof loc X Y).hom ≫
      (loc).map Limits.prod.snd =
    (loc).map (Limits.prod.map (𝟙 (SSet.toCGWH.{u, v}.obj (SSet.stdSimplex.obj i)))
      (SSet.toCGWH.map
        (CartesianMonoidalCategory.snd (((Q).obj X).obj (op i)) (((Q).obj Y).obj (op i)))) ≫
        geometricGenerator ((Q).obj Y) i) :=
  localizedGeometricComparison_generator_snd hfib d tc sk cof_cof cof_triv hcof loc X Y i

end CGWHChosenRealizationComparisonTest
