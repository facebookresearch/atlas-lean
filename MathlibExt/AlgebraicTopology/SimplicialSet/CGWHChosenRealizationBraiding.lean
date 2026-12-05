/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SimplicialSet.CGWHChosenRealizationAssociativity
public import MathlibExt.AlgebraicTopology.SimplicialSet.NativeRealizationBraided

/-!
# Braiding of the descended native geometric comparison

The original CGWH swap interchanges the two product projections of the geometric
comparison. The chosen diagram swap uses the actual outer replacement of the native
braiding. Both orientations of the descended comparison are read in the original charts.
The square with both inner counits retains the original unreplaced diagram swap as well.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u v wκ uH vH uD vD

open CategoryTheory Limits MorphismProperty MonoidalCategory BraidedCategory HomotopicalAlgebra
open SSet.RealizationDiagonalGenerators
  (realization scalar geometricTensorIso geometricTensorIso_natural geometricTensorIso_hom_fst
    geometricTensorIso_hom_snd geometricComparison geometricComparison_hom comparison_braiding)

namespace SSet.DerivedNativeRealizationTensor

local notation "F" => SSet.toCGWH

/-- The projection-preserving geometric tensorator intertwines the original swaps. -/
theorem geometricTensor_braiding (A B : SSet.{v}) :
    (geometricTensorIso.{u, v} A B).hom ≫
      (Limits.prod.braiding (SSet.toCGWH.{u, v}.obj A) ((F).obj B)).hom =
    (F).map (β_ A B).hom ≫ (geometricTensorIso.{u, v} B A).hom := by
  apply Limits.prod.hom_ext <;>
    simp [Limits.prod.braiding, geometricTensorIso_hom_fst, geometricTensorIso_hom_snd,
      ← Functor.map_comp, CartesianMonoidalCategory.braiding_hom_fst,
      CartesianMonoidalCategory.braiding_hom_snd]

/-- The actual native coend comparison commutes with the geometric swap before replacement. -/
theorem geometricComparison_braiding (X Y : SimplicialObject SSet.{v}) :
    (geometricComparison.{u, v} X Y).hom ≫
      (Limits.prod.braiding ((F).obj (realization.obj X)) ((F).obj (realization.obj Y))).hom =
    (F).map (realization.map (β_ X Y).hom) ≫ (geometricComparison.{u, v} Y X).hom := by
  rw [geometricComparison_hom, geometricComparison_hom, Category.assoc, geometricTensor_braiding,
    ← (F).map_comp_assoc, comparison_braiding, (F).map_comp_assoc]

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

local notation "R" => SimplicialObject.reedyStructure
local notation "Q" =>
  @CofibrantReplacementData.Q _ _ (ReedyModel.generatedModelCategory R d) (replacement d)
local notation "q" =>
  @CofibrantReplacementData.q _ _ (ReedyModel.generatedModelCategory R d) (replacement d)

private theorem chosenSimplicialBraiding (X Y : SimplicialObject SSet.{v}) :
    comparison d X Y ≫ (β_ (realization.obj ((Q).obj X)) (realization.obj ((Q).obj Y))).hom =
      realization.map ((Q).map (β_ ((Q).obj X) ((Q).obj Y)).hom) ≫ comparison d Y X := by
  let b := (β_ ((Q).obj X) ((Q).obj Y)).hom
  have hq : (Q).map b ≫ (q).app ((Q).obj Y ⊗ (Q).obj X) =
      (q).app ((Q).obj X ⊗ (Q).obj Y) ≫ b := (q).naturality b
  simp only [comparison, Category.assoc]
  rw [comparison_braiding, ← realization.map_comp_assoc, ← hq, realization.map_comp_assoc]

/-- The actual swap on the source is geometric realization of Q applied to the native swap. -/
abbrev geometricChosenSourceSwap (X Y : SimplicialObject SSet.{v}) :=
  SSet.toCGWH.{u, v}.map (realization.map ((Q).map (β_ ((Q).obj X) ((Q).obj Y)).hom))

/-- The actual swap on the target is the original selected CGWH product swap. -/
abbrev geometricChosenTargetSwap (X Y : SimplicialObject SSet.{v}) :=
  Limits.prod.braiding (SSet.toCGWH.{u, v}.obj (realization.obj ((Q).obj X)))
    ((F).obj (realization.obj ((Q).obj Y)))

/-- The exact chosen comparison commutes with both original swaps, before localization. -/
theorem geometricForward_braiding (X Y : SimplicialObject SSet.{v}) :
    geometricForward.{u, v} d X Y ≫ (geometricChosenTargetSwap d X Y).hom =
      geometricChosenSourceSwap d X Y ≫ geometricForward d Y X := by
  rw [geometricForward, geometricForward, Category.assoc, geometricTensor_braiding,
    ← (F).map_comp_assoc, chosenSimplicialBraiding, (F).map_comp_assoc]

/-- The original product map of the actual realized inner counits. -/
abbrev geometricInnerCounits (X Y : SimplicialObject SSet.{v}) :=
  Limits.prod.map (SSet.toCGWH.{u, v}.map (realization.map ((q).app X)))
    ((F).map (realization.map ((q).app Y)))

/-- The chosen geometric comparison retains the actual outer and both inner counits. -/
theorem geometricForward_counits (X Y : SimplicialObject SSet.{v}) :
    geometricForward.{u, v} d X Y ≫ geometricInnerCounits d X Y =
    (F).map (realization.map ((q).app ((Q).obj X ⊗ (Q).obj Y) ≫ ((q).app X ⊗ₘ (q).app Y))) ≫
      (geometricComparison X Y).hom := by
  rw [geometricForward, Category.assoc, ← geometricTensorIso_natural,
    ← (F).map_comp_assoc, chosenComparison_counit_square, (F).map_comp_assoc,
    geometricComparison_hom]
  rfl

/-- Swap and apply both inner counits, or retain the same outer counit and swap the original
unreplaced diagrams. This pins all the chosen maps simultaneously. -/
theorem geometricForward_braiding_counits (X Y : SimplicialObject SSet.{v}) :
    geometricForward.{u, v} d X Y ≫ (geometricChosenTargetSwap d X Y).hom ≫
      geometricInnerCounits d Y X =
    (F).map (realization.map ((q).app ((Q).obj X ⊗ (Q).obj Y) ≫
      ((q).app X ⊗ₘ (q).app Y) ≫ (β_ X Y).hom)) ≫ (geometricComparison Y X).hom := by
  let b := (Limits.prod.braiding (SSet.toCGWH.{u, v}.obj (realization.obj X))
    ((F).obj (realization.obj Y))).hom
  have h : (geometricChosenTargetSwap.{u, v} d X Y).hom ≫ geometricInnerCounits d Y X =
      geometricInnerCounits d X Y ≫ b := by
    apply Limits.prod.hom_ext <;> simp [Limits.prod.braiding, geometricInnerCounits, b]
  rw [h, ← Category.assoc, geometricForward_counits, Category.assoc]
  change _ ≫ (geometricComparison X Y).hom ≫
    (Limits.prod.braiding ((F).obj (realization.obj X)) ((F).obj (realization.obj Y))).hom = _
  rw [geometricComparison_braiding, ← (F).map_comp_assoc, ← realization.map_comp, Category.assoc]

variable {H : Type uH} [Category.{vH} H] (loc : CGWH.{u, v} ⥤ H)
  [loc.IsLocalization (CGWH.weakHomotopyEquivalences.{u, v})]
  {D : Type uD} [Category.{vD} D] (dl : SimplicialObject SSet.{v} ⥤ D)
  [dl.IsLocalization diagramWeak]

local notation "sFac" => geometricSourceFac hfib d tc sk cof_cof cof_triv hcof loc dl
local notation "tFac" => geometricTargetFac hfib d tc sk cof_cof cof_triv hcof loc dl
local notation "desc" => descendedGeometricComparison hfib d tc sk cof_cof cof_triv hcof loc dl

/-- The same descended isomorphism, conjugated by both original factorization isomorphisms. -/
def geometricChartedIso (X Y : SimplicialObject SSet.{v}) :
    (geometricSource d loc).obj (X, Y) ≅ (geometricTarget d loc).obj (X, Y) :=
  ((sFac).app (X, Y)).symm ≪≫
    ((desc).app (dl.obj X, dl.obj Y) ≪≫ (tFac).app (X, Y))

local notation "e" => geometricChartedIso hfib d tc sk cof_cof cof_triv hcof loc dl

/-- This charted forward map is the original map already used for associativity. -/
theorem geometricChartedIso_hom (X Y : SimplicialObject SSet.{v}) :
    (e X Y).hom = geometricInCharts hfib d tc sk cof_cof cof_triv hcof loc dl X Y := rfl

/-- The inverse orientation uses precisely the reverse original factorization maps. -/
theorem geometricChartedIso_inv (X Y : SimplicialObject SSet.{v}) :
    (e X Y).inv = (tFac).inv.app (X, Y) ≫ (desc).inv.app (dl.obj X, dl.obj Y) ≫
      (sFac).hom.app (X, Y) := by
  simp only [geometricChartedIso, Iso.trans_inv, Iso.symm_inv, Iso.app_inv, Iso.app_hom,
    Category.assoc]

/-- The forward cotensorator, in its exact localization charts, commutes with the swaps. -/
theorem geometricChartedIso_braiding_hom (X Y : SimplicialObject SSet.{v}) :
    (e X Y).hom ≫ loc.map (geometricChosenTargetSwap d X Y).hom =
      loc.map (geometricChosenSourceSwap d X Y) ≫ (e Y X).hom := by
  rw [geometricChartedIso_hom, geometricChartedIso_hom, geometricInCharts_eq, geometricInCharts_eq]
  have h := congrArg (fun k => loc.map k) (geometricForward_braiding.{u, v} d X Y)
  simp only [Functor.map_comp] at h
  exact h

/-- The inverse tensorator of the same charted isomorphism commutes with the same swaps. -/
theorem geometricChartedIso_braiding_inv (X Y : SimplicialObject SSet.{v}) :
    loc.map (geometricChosenTargetSwap d X Y).hom ≫ (e Y X).inv =
      (e X Y).inv ≫ loc.map (geometricChosenSourceSwap d X Y) := by
  apply (cancel_epi (e X Y).hom).mp
  apply (cancel_mono (e Y X).hom).mp
  simpa only [Category.assoc, Iso.inv_hom_id, Iso.hom_inv_id_assoc, Category.comp_id] using
    geometricChartedIso_braiding_hom hfib d tc sk cof_cof cof_triv hcof loc dl X Y

/-- The charted comparison commutes with the original swaps and all the chosen counit maps. -/
theorem geometricChartedIso_braiding_counits (X Y : SimplicialObject SSet.{v}) :
    (e X Y).hom ≫ loc.map (geometricChosenTargetSwap d X Y).hom ≫
      loc.map (geometricInnerCounits d Y X) =
    loc.map ((F).map (realization.map ((q).app ((Q).obj X ⊗ (Q).obj Y) ≫
      ((q).app X ⊗ₘ (q).app Y) ≫ (β_ X Y).hom))) ≫ loc.map (geometricComparison Y X).hom := by
  rw [geometricChartedIso_hom, geometricInCharts_eq]
  have h := congrArg (fun k => loc.map k) (geometricForward_braiding_counits.{u, v} d X Y)
  simp only [Functor.map_comp] at h ⊢
  exact h

end SSet.DerivedNativeRealizationTensor
