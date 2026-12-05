/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SimplicialSet.CGWHGeometricRealizationComparison

/-!
# Braidedness of the actual chosen geometric realization

The source and target charts identify the two localized braidings with the original chosen
swaps. The swap square for the actual cotensorator then descends along the product localization.
This equips the specified strong monoidal lift with a braided structure without changing its data.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u v wκ uH vH uD vD

open CategoryTheory Limits MorphismProperty MonoidalCategory BraidedCategory HomotopicalAlgebra
open CategoryTheory.Functor.OplaxMonoidal (δ)
open CategoryTheory.Functor.LaxMonoidal (μ)
open SSet.RealizationDiagonalGenerators (realization scalar)
open scoped CategoryTheory.Prod CGWH

namespace SSet.DerivedNativeRealizationTensor

local notation "F" => SSet.toCGWH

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
  {H : Type uH} [Category.{vH} H] (loc : CGWH.{u, v} ⥤ H)
  [loc.IsLocalization (CGWH.weakHomotopyEquivalences.{u, v})]
  [diagramWeak.{v}.IsMonoidal]
  {D : Type uD} [Category.{vD} D] (dl : SimplicialObject SSet.{v} ⥤ D)
  [dl.IsLocalization diagramWeak]

local notation "R" => SimplicialObject.reedyStructure
local notation "Q" =>
  @CofibrantReplacementData.Q _ _ (ReedyModel.generatedModelCategory R d) (replacement d)
local notation "q" =>
  @CofibrantReplacementData.q _ _ (ReedyModel.generatedModelCategory R d) (replacement d)
local notation "DL" => tensorLocalization dl
local notation "CL" => CGWH.pointProductLocalization loc
local notation "P" => realization ⋙ (F) ⋙ (CL)

local notation "G" => chosenGeometricRealizationLift hfib d tc sk cof_cof cof_triv hcof loc dl
local notation "hGM" => chosenGeometricRealizationMonoidal hfib d tc sk cof_cof cof_triv hcof loc dl
local notation "chart" => chosenGeometricNativeChart hfib d tc sk cof_cof cof_triv hcof loc dl
local notation "facQ" => chosenGeometricRealizationFac hfib d tc sk cof_cof cof_triv hcof loc dl
local notation "muD" => diagramTensorChart dl
local notation "muC" => CGWH.localizedPointProductChart loc
local notation "S" => tensor (LocalizedDiagramTensor dl) ⋙ G
local notation "T" => Functor.prod G G ⋙ tensor (CGWH.LocalizedPointProductCategory loc)
local notation "RR" => realization ⋙ (F)

local notation "bridge" => geometricTensorCounit hfib d tc sk cof_cof cof_triv hcof loc
local notation "sourceFac" => geometricUnarySourceFac hfib d tc sk cof_cof cof_triv hcof loc dl
local notation "targetFac" => geometricUnaryTargetFac hfib d tc sk cof_cof cof_triv hcof loc dl
local notation "sourceLink" => chosenGeometricSourceLink hfib d tc sk cof_cof cof_triv hcof loc dl
local notation "targetLink" => chosenGeometricTargetLink hfib d tc sk cof_cof cof_triv hcof loc dl
local notation "oldSourceFac" => geometricSourceFac hfib d tc sk cof_cof cof_triv hcof (CL) (DL)
local notation "oldTargetFac" => geometricTargetFac hfib d tc sk cof_cof cof_triv hcof (CL) (DL)
local notation "desc" => descendedGeometricComparison hfib d tc sk cof_cof cof_triv hcof (CL) (DL)

omit [diagramWeak.{v}.IsMonoidal] in
/-- Swapping commutes with the original outer and both inner generated counits. -/
private theorem geometricTensorCounit_swap (X Y : SimplicialObject SSet.{v}) :
    (CL).map (geometricChosenSourceSwap d X Y) ≫ (bridge Y X).hom =
      (bridge X Y).hom ≫ (P).map (β_ X Y).hom := by
  let b := (β_ ((Q).obj X) ((Q).obj Y)).hom
  have hq := (q).naturality b
  change (Q).map b ≫ (q).app ((Q).obj Y ⊗ (Q).obj X) =
    (q).app ((Q).obj X ⊗ (Q).obj Y) ≫ b at hq
  have h : (Q).map b ≫ (q).app ((Q).obj Y ⊗ (Q).obj X) ≫ ((q).app Y ⊗ₘ (q).app X) =
      (q).app ((Q).obj X ⊗ (Q).obj Y) ≫ ((q).app X ⊗ₘ (q).app Y) ≫ (β_ X Y).hom := by
    rw [← Category.assoc, hq, Category.assoc]
    exact congrArg (fun k => (q).app ((Q).obj X ⊗ (Q).obj Y) ≫ k)
      (braiding_naturality ((q).app X) ((q).app Y)).symm
  have hh := congrArg (fun k => (P).map k) h
  simp only [Functor.map_comp] at hh
  change (P).map ((Q).map b) ≫
      ((P).map ((q).app ((Q).obj Y ⊗ (Q).obj X)) ≫ (P).map ((q).app Y ⊗ₘ (q).app X)) =
    ((P).map ((q).app ((Q).obj X ⊗ (Q).obj Y)) ≫ (P).map ((q).app X ⊗ₘ (q).app Y)) ≫
      (P).map (β_ X Y).hom
  rw [Category.assoc]
  exact hh

/-- The source chart carries the image of the diagram braiding to the actual replaced swap. -/
theorem geometricUnarySourceFac_swap (X Y : SimplicialObject SSet.{v}) :
    (G).map (β_ ((DL).obj X) ((DL).obj Y)).hom ≫ (sourceFac).hom.app (Y, X) =
      (sourceFac).hom.app (X, Y) ≫ (CL).map (geometricChosenSourceSwap d X Y) := by
  let b := (β_ X Y).hom
  have hn := (chart).hom.naturality b
  change (G).map ((DL).map b) ≫ (chart).hom.app (Y ⊗ X) =
    (chart).hom.app (X ⊗ Y) ≫ (P).map b at hn
  have hd : (β_ ((DL).obj X) ((DL).obj Y)).hom ≫ (muD Y X).hom =
      (muD X Y).hom ≫ (DL).map b := by
    rw [localized_diagram_braiding dl X Y, Category.assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  have hg := congrArg (fun k => (G).map k) hd
  simp only [Functor.map_comp] at hg
  apply (cancel_mono (bridge Y X).hom).mp
  change ((G).map (β_ ((DL).obj X) ((DL).obj Y)).hom ≫
      (((G).map (muD Y X).hom ≫ (chart).hom.app (Y ⊗ X)) ≫ (bridge Y X).inv)) ≫
        (bridge Y X).hom =
    ((((G).map (muD X Y).hom ≫ (chart).hom.app (X ⊗ Y)) ≫ (bridge X Y).inv) ≫
      (CL).map (geometricChosenSourceSwap d X Y)) ≫ (bridge Y X).hom
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [geometricTensorCounit_swap hfib d tc sk cof_cof cof_triv hcof loc X Y,
    Iso.inv_hom_id_assoc, ← hn, ← Category.assoc, hg, Category.assoc]

/-- The target chart carries the actual CGWH braiding to the selected point-set product swap. -/
theorem geometricUnaryTargetFac_swap (X Y : SimplicialObject SSet.{v}) :
    (β_ ((G).obj ((DL).obj X)) ((G).obj ((DL).obj Y))).hom ≫
        (targetFac).hom.app (Y, X) =
      (targetFac).hom.app (X, Y) ≫ (CL).map (geometricChosenTargetSwap d X Y).hom := by
  let AX := (RR).obj ((Q).obj X)
  let AY := (RR).obj ((Q).obj Y)
  have hn := braiding_naturality ((facQ).hom.app X) ((facQ).hom.app Y)
  change ((facQ).hom.app X ⊗ₘ (facQ).hom.app Y) ≫ (β_ ((CL).obj AX) ((CL).obj AY)).hom =
    (β_ ((G).obj ((DL).obj X)) ((G).obj ((DL).obj Y))).hom ≫
      ((facQ).hom.app Y ⊗ₘ (facQ).hom.app X) at hn
  have hb : (β_ ((CL).obj AX) ((CL).obj AY)).hom ≫ (muC AY AX).hom =
      (muC AX AY).hom ≫ (CL).map (geometricChosenTargetSwap d X Y).hom := by
    rw [CGWH.localizedPointProduct_braiding loc AX AY, Category.assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
    rfl
  change (β_ ((G).obj ((DL).obj X)) ((G).obj ((DL).obj Y))).hom ≫
      (((facQ).hom.app Y ⊗ₘ (facQ).hom.app X) ≫ (muC AY AX).hom) =
    (((facQ).hom.app X ⊗ₘ (facQ).hom.app Y) ≫ (muC AX AY).hom) ≫
      (CL).map (geometricChosenTargetSwap d X Y).hom
  rw [← Category.assoc, ← hn, Category.assoc, hb, Category.assoc]

/-- Read the source swap through the link to the original binary lift and its original chart. -/
theorem chosenGeometricSourceLink_swap (X Y : SimplicialObject SSet.{v}) :
    (G).map (β_ ((DL).obj X) ((DL).obj Y)).hom ≫
        (sourceLink).hom.app ((DL).obj Y, (DL).obj X) ≫ (oldSourceFac).hom.app (Y, X) =
      (sourceLink).hom.app ((DL).obj X, (DL).obj Y) ≫ (oldSourceFac).hom.app (X, Y) ≫
        (CL).map (geometricChosenSourceSwap d X Y) := by
  rw [chosenGeometricSourceLink_fac hfib d tc sk cof_cof cof_triv hcof loc dl Y X,
    ← Category.assoc, chosenGeometricSourceLink_fac hfib d tc sk cof_cof cof_triv hcof loc dl X Y]
  exact geometricUnarySourceFac_swap hfib d tc sk cof_cof cof_triv hcof loc dl X Y

/-- Read the target swap through the link to the original binary lift and its original chart. -/
theorem chosenGeometricTargetLink_swap (X Y : SimplicialObject SSet.{v}) :
    (β_ ((G).obj ((DL).obj X)) ((G).obj ((DL).obj Y))).hom ≫
        (targetLink).hom.app ((DL).obj Y, (DL).obj X) ≫ (oldTargetFac).hom.app (Y, X) =
      (targetLink).hom.app ((DL).obj X, (DL).obj Y) ≫ (oldTargetFac).hom.app (X, Y) ≫
        (CL).map (geometricChosenTargetSwap d X Y).hom := by
  rw [chosenGeometricTargetLink_fac hfib d tc sk cof_cof cof_triv hcof loc dl Y X,
    ← Category.assoc, chosenGeometricTargetLink_fac hfib d tc sk cof_cof cof_triv hcof loc dl X Y]
  exact geometricUnaryTargetFac_swap hfib d tc sk cof_cof cof_triv hcof loc dl X Y

local notation "oldComparison" => geometricChartedIso hfib d tc sk cof_cof cof_triv hcof (CL) (DL)

private theorem geometricCotensorator_linked (X Y : SimplicialObject SSet.{v}) :
    letI := hGM
    δ G ((DL).obj X) ((DL).obj Y) ≫
        (targetLink).hom.app ((DL).obj X, (DL).obj Y) ≫ (oldTargetFac).hom.app (X, Y) =
      (sourceLink).hom.app ((DL).obj X, (DL).obj Y) ≫ (oldSourceFac).hom.app (X, Y) ≫
        (oldComparison X Y).hom := by
  let _ := hGM
  have he : (oldComparison X Y).hom =
      (localizedGeometricComparison hfib d tc sk cof_cof cof_triv hcof (CL) X Y).hom := by
    rw [geometricChartedIso_hom, geometricInCharts_eq, localizedGeometricComparison_hom_forward]
  calc
    _ = δ G ((DL).obj X) ((DL).obj Y) ≫ (targetFac).hom.app (X, Y) := by
      rw [chosenGeometricTargetLink_fac hfib d tc sk cof_cof cof_triv hcof loc dl X Y]
    _ = (sourceFac).hom.app (X, Y) ≫
        (localizedGeometricComparison hfib d tc sk cof_cof cof_triv hcof (CL) X Y).hom :=
      chosenGeometricTensor_inCharts hfib d tc sk cof_cof cof_triv hcof loc dl X Y
    _ = _ := by
      rw [← Category.assoc, chosenGeometricSourceLink_fac hfib d tc sk cof_cof cof_triv hcof loc dl,
        he]

/-- At original pairs the cotensorator commutes with the two actual localized braidings. -/
theorem chosenGeometric_braiding_onOriginal (X Y : SimplicialObject SSet.{v}) :
    letI := hGM
    let A := (DL).obj X
    let B := (DL).obj Y
    δ G A B ≫ (β_ ((G).obj A) ((G).obj B)).hom =
      (G).map (β_ A B).hom ≫ δ G B A := by
  let _ := hGM
  let A := (DL).obj X
  let B := (DL).obj Y
  let post := (targetLink).hom.app (B, A) ≫ (oldTargetFac).hom.app (Y, X)
  let sourceXY := (sourceLink).hom.app (A, B) ≫ (oldSourceFac).hom.app (X, Y)
  let sourceYX := (sourceLink).hom.app (B, A) ≫ (oldSourceFac).hom.app (Y, X)
  let targetXY := (targetLink).hom.app (A, B) ≫ (oldTargetFac).hom.app (X, Y)
  let bs := (CL).map (geometricChosenSourceSwap d X Y)
  let bt := (CL).map (geometricChosenTargetSwap d X Y).hom
  have hs : (G).map (β_ A B).hom ≫ sourceYX = sourceXY ≫ bs := by
    simpa only [sourceYX, sourceXY, A, B, bs, Category.assoc] using
      chosenGeometricSourceLink_swap hfib d tc sk cof_cof cof_triv hcof loc dl X Y
  have ht : (β_ ((G).obj A) ((G).obj B)).hom ≫ post = targetXY ≫ bt := by
    simpa only [post, targetXY, A, B, bt, Category.assoc] using
      chosenGeometricTargetLink_swap hfib d tc sk cof_cof cof_triv hcof loc dl X Y
  have hXY : δ G A B ≫ targetXY = sourceXY ≫ (oldComparison X Y).hom := by
    simpa only [targetXY, sourceXY, A, B, Category.assoc] using
      geometricCotensorator_linked hfib d tc sk cof_cof cof_triv hcof loc dl X Y
  have hYX : δ G B A ≫ post = sourceYX ≫ (oldComparison Y X).hom := by
    simpa only [post, sourceYX, A, B, Category.assoc] using
      geometricCotensorator_linked hfib d tc sk cof_cof cof_triv hcof loc dl Y X
  change δ G A B ≫ (β_ ((G).obj A) ((G).obj B)).hom = (G).map (β_ A B).hom ≫ δ G B A
  apply (cancel_mono post).mp
  calc
    _ = (δ G A B ≫ targetXY) ≫ bt :=
      (Category.assoc _ _ _).trans
        ((congrArg (fun k => δ G A B ≫ k) ht).trans (Category.assoc _ _ _).symm)
    _ = sourceXY ≫ bs ≫ (oldComparison Y X).hom := by
      rw [hXY, Category.assoc,
        geometricChartedIso_braiding_hom hfib d tc sk cof_cof cof_triv hcof (CL) (DL) X Y]
    _ = _ := by rw [← Category.assoc, ← hs, Category.assoc, ← hYX, Category.assoc]

/-- The actual swap as a natural transformation on an uncurried product category. -/
private def tensorSwap (C : Type*) [Category* C] [MonoidalCategory C] [BraidedCategory C] :
    tensor C ⟶ CategoryTheory.Prod.swap C C ⋙ tensor C where
  app X := (β_ X.1 X.2).hom
  naturality := fun _ _ f => braiding_naturality f.1 f.2

local notation "E" => LocalizedDiagramTensor dl
local notation "K" => CGWH.LocalizedPointProductCategory loc
local notation "swap" => CategoryTheory.Prod.swap E E
local notation "cotensor" => chosenGeometricCotensorator hfib d tc sk cof_cof cof_triv hcof loc dl

private def targetSwap : T ⟶ swap ⋙ T where
  app X := (β_ ((G).obj X.1) ((G).obj X.2)).hom
  naturality := fun _ _ f => braiding_naturality ((G).map f.1) ((G).map f.2)

/-- The square is an equality of natural transformations, checked by faithful restriction
along the product of the two actual diagram localization functors. -/
theorem chosenGeometric_braiding (A B : E) :
    letI := hGM
    δ G A B ≫ (β_ ((G).obj A) ((G).obj B)).hom = (G).map (β_ A B).hom ≫ δ G B A := by
  let _ := hGM
  have h : cotensor ≫ targetSwap hfib d tc sk cof_cof cof_triv hcof loc dl =
      (Functor.whiskerRight (tensorSwap E) G) ≫ Functor.whiskerLeft swap cotensor := by
    apply Localization.natTrans_ext ((DL).prod (DL)) (diagramWeak.prod diagramWeak)
    rintro ⟨X, Y⟩
    exact chosenGeometric_braiding_onOriginal hfib d tc sk cof_cof cof_triv hcof loc dl X Y
  exact NatTrans.congr_app h (A, B)

/-- The inverse tensorator of this same strong monoidal functor satisfies the braided law. -/
theorem chosenGeometric_lax_braiding (A B : E) :
    letI := hGM
    μ G A B ≫ (G).map (β_ A B).hom = (β_ ((G).obj A) ((G).obj B)).hom ≫ μ G B A := by
  let _ := hGM
  apply (cancel_mono (δ G B A)).mp
  simpa only [Category.assoc, Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.μ_δ,
    Category.comp_id] using congrArg (fun k => μ G A B ≫ k)
      (chosenGeometric_braiding hfib d tc sk cof_cof cof_triv hcof loc dl A B).symm

/-- The actual chosen geometric realization is braided with its unchanged monoidal structure. -/
@[instance_reducible]
def chosenGeometricRealizationBraided : (G).Braided where
  toMonoidal := hGM
  braided := chosenGeometric_lax_braiding hfib d tc sk cof_cof cof_triv hcof loc dl

end SSet.DerivedNativeRealizationTensor
