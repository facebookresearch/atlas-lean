/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SimplicialSet.CGWHChosenRealizationBraiding

/-!
# Both geometric swap equations in the canonical localizations

Use the actual chosen outer Q-map and both literal localization charts in both orientations.
The test also retains the three actual counits in the square with the unreplaced swap.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

universe u v wκ

open CategoryTheory Limits MorphismProperty MonoidalCategory BraidedCategory HomotopicalAlgebra
open SSet.RealizationDiagonalGenerators (realization scalar geometricComparison)
open SSet.DerivedNativeRealizationTensor

namespace CGWHChosenRealizationBraidingTest

/-- The geometric swap is the actual product swap, with the two original projections. -/
theorem exact_swap_maps (A B : CGWH.{u, v}) :
    (Limits.prod.braiding A B).hom ≫ Limits.prod.fst = Limits.prod.snd ∧
      (Limits.prod.braiding A B).hom ≫ Limits.prod.snd = Limits.prod.fst := by
  simp [Limits.prod.braiding]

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
local notation "R" => SimplicialObject.reedyStructure
local notation "Q" =>
  @CofibrantReplacementData.Q _ _ (ReedyModel.generatedModelCategory R d) (replacement d)
local notation "q" =>
  @CofibrantReplacementData.q _ _ (ReedyModel.generatedModelCategory R d) (replacement d)
local notation "sFac" => geometricSourceFac hfib d tc sk cof_cof cof_triv hcof loc dl
local notation "tFac" => geometricTargetFac hfib d tc sk cof_cof cof_triv hcof loc dl
local notation "desc" => descendedGeometricComparison hfib d tc sk cof_cof cof_triv hcof loc dl
local notation "e" => geometricChartedIso hfib d tc sk cof_cof cof_triv hcof loc dl

example (X Y : SimplicialObject SSet.{v}) :
    (e X Y).hom = (sFac).inv.app (X, Y) ≫ (desc).hom.app ((dl).obj X, (dl).obj Y) ≫
      (tFac).hom.app (X, Y) := rfl

example (X Y : SimplicialObject SSet.{v}) :
    (e X Y).inv = (tFac).inv.app (X, Y) ≫ (desc).inv.app ((dl).obj X, (dl).obj Y) ≫
      (sFac).hom.app (X, Y) :=
  geometricChartedIso_inv hfib d tc sk cof_cof cof_triv hcof loc dl X Y

example (X Y : SimplicialObject SSet.{v}) :
    let a := SSet.toCGWH.{u, v}.obj (realization.obj ((Q).obj X))
    let b := SSet.toCGWH.{u, v}.obj (realization.obj ((Q).obj Y))
    let swap := (loc).map (SSet.toCGWH.{u, v}.map
      (realization.map ((Q).map (β_ ((Q).obj X) ((Q).obj Y)).hom)))
    ((e X Y).hom ≫ (loc).map (Limits.prod.braiding a b).hom = swap ≫ (e Y X).hom) ∧
      ((loc).map (Limits.prod.braiding a b).hom ≫ (e Y X).inv = (e X Y).inv ≫ swap) :=
  ⟨geometricChartedIso_braiding_hom hfib d tc sk cof_cof cof_triv hcof loc dl X Y,
    geometricChartedIso_braiding_inv hfib d tc sk cof_cof cof_triv hcof loc dl X Y⟩

example (X Y : SimplicialObject SSet.{v}) :
    (e X Y).hom ≫ (loc).map (geometricChosenTargetSwap.{u, v} d X Y).hom ≫
      (loc).map (Limits.prod.map
        (SSet.toCGWH.map (realization.map ((q).app Y)))
        (SSet.toCGWH.map (realization.map ((q).app X)))) =
    (loc).map (SSet.toCGWH.map (realization.map ((q).app ((Q).obj X ⊗ (Q).obj Y) ≫
      ((q).app X ⊗ₘ (q).app Y) ≫ (β_ X Y).hom))) ≫ (loc).map (geometricComparison Y X).hom :=
  geometricChartedIso_braiding_counits hfib d tc sk cof_cof cof_triv hcof loc dl X Y

end CGWHChosenRealizationBraidingTest
