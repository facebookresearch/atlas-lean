/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SimplicialSet.NativeLocalizedDiagramProduct
public import MathlibExt.AlgebraicTopology.SimplicialSet.CGWHGeometricRealizationBraided
public import MathlibExt.Topology.Category.CGWH.LocalizedCartesianMonoidal

/-!
# The chosen geometric realization takes the actual localized binary projections to a product

The forward cotensorator transports the target binary cone. Its two legs are exactly the maps
of the two descended source projections. The verification uses the original pointwise
projections and the unchanged chosen realization and product factorization charts.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u v wκ uH vH uD vD

open CategoryTheory Limits MorphismProperty MonoidalCategory HomotopicalAlgebra
open CategoryTheory.Functor.OplaxMonoidal (δ)
open SSet.RealizationDiagonalGenerators
  (realization scalar realizationMonoidal geometricComparison geometricComparison_hom)
open scoped CategoryTheory.Prod

namespace SSet.DerivedNativeRealizationTensor

attribute [local instance] CGWH.pointProductCartesian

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
local notation "E" => LocalizedDiagramTensor dl
local notation "K" => CGWH.LocalizedPointProductCategory loc
local notation "cotensor" => chosenGeometricCotensorator hfib d tc sk cof_cof cof_triv hcof loc dl

private theorem nativeTensorChart_forward (X Y : SimplicialObject SSet.{v}) :
    letI := hGM
    δ G ((DL).obj X) ((DL).obj Y) ≫ ((chart).hom.app X ⊗ₘ (chart).hom.app Y) ≫
        (muC ((RR).obj X) ((RR).obj Y)).hom =
      (G).map (muD X Y).hom ≫ (chart).hom.app (X ⊗ Y) ≫ (CL).map (geometricComparison X Y).hom := by
  let _ := hGM
  have h := chosenGeometricNativeTensorChart hfib d tc sk cof_cof cof_triv hcof loc dl X Y
  have h' := congrArg (fun k => (G).map (muD X Y).hom ≫ k) h
  exact (Iso.hom_inv_id_assoc ((G).mapIso (muD X Y)) _).symm.trans h'

omit [ModelCategory SSet.{v}] [diagramWeak.{v}.IsMonoidal] in
private theorem geometricComparison_project_fst (X Y : SimplicialObject SSet.{v}) :
    (geometricComparison.{u, v} X Y).hom ≫ Limits.prod.fst =
      (RR).map (CartesianMonoidalCategory.fst X Y) := by
  let _ := realizationMonoidal.{v}
  let _ := toCGWH_pointProductMonoidal.{u, v}
  have h := Functor.OplaxMonoidal.δ_fst (realization ⋙ SSet.toCGWH.{u, v}) X Y
  change ((F).map (δ realization X Y) ≫ δ SSet.toCGWH.{u, v} (realization.obj X)
    (realization.obj Y)) ≫ Limits.prod.fst = (RR).map (CartesianMonoidalCategory.fst X Y) at h
  rw [SSet.RealizationDiagonalGenerators.realizationMonoidal_δ, toCGWH_pointProduct_δ,
    ← geometricComparison_hom] at h
  exact h

private def targetFst : tensor K ⟶ CategoryTheory.Prod.fst K K :=
  (CGWH.localizedPointSetProductIsoTensor loc).inv ≫ CGWH.localizedPointSetProductFst (CL)

/-- On original pairs, the realized fst projection is the original projection in the unchanged
geometric tensor chart. -/
theorem chosenGeometric_map_fst_onOriginal (X Y : SimplicialObject SSet.{v}) :
    letI := hGM
    let A := (DL).obj X
    let B := (DL).obj Y
    (G).map ((nativeLocalizedDiagramFst dl).app (A, B)) =
      δ G A B ≫ CGWH.localizedPointProductTensorFst loc ((G).obj A) ((G).obj B) := by
  let _ := hGM
  let A := (DL).obj X
  let B := (DL).obj Y
  let p := CartesianMonoidalCategory.fst X Y
  let CX := (RR).obj X
  let CY := (RR).obj Y
  let projection : CX ⨯ CY ⟶ (RR).obj X := Limits.prod.fst
  let c := (chart).hom.app X
  let t := (chart).hom.app X ⊗ₘ (chart).hom.app Y
  let mu := (muC CX CY).hom
  let e := (geometricComparison.{u, v} X Y).hom
  have hn := (chart).hom.naturality p
  change (G).map ((DL).map p) ≫ (chart).hom.app X =
    (chart).hom.app (X ⊗ Y) ≫ (CL).map ((RR).map p) at hn
  have hp := (targetFst loc).naturality
    (((chart).hom.app X, (chart).hom.app Y) : ((G).obj A, (G).obj B) ⟶
      ((CL).obj CX, (CL).obj CY))
  change t ≫ CGWH.localizedPointProductTensorFst loc ((CL).obj CX) ((CL).obj CY) =
    CGWH.localizedPointProductTensorFst loc ((G).obj A) ((G).obj B) ≫ c at hp
  change (G).map ((nativeLocalizedDiagramFst dl).app (A, B)) =
    δ G A B ≫ CGWH.localizedPointProductTensorFst loc ((G).obj A) ((G).obj B)
  apply (cancel_mono c).mp
  calc
    _ = (G).map (muD X Y).hom ≫ (G).map ((DL).map p) ≫ c := by
      have hd := (nativeLocalizedDiagram_projections dl X Y).1
      rw [hd, Functor.map_comp, Category.assoc]
    _ = (G).map (muD X Y).hom ≫ (chart).hom.app (X ⊗ Y) ≫ (CL).map ((RR).map p) :=
      congrArg (fun k => (G).map (muD X Y).hom ≫ k) hn
    _ = (G).map (muD X Y).hom ≫ (chart).hom.app (X ⊗ Y) ≫ (CL).map e ≫ (CL).map projection := by
      have he : (CL).map e ≫ (CL).map projection = (CL).map ((RR).map p) :=
        ((CL).map_comp e projection).symm.trans
          (congrArg (fun k => (CL).map k) (geometricComparison_project_fst X Y))
      exact congrArg (fun k => (G).map (muD X Y).hom ≫ (chart).hom.app (X ⊗ Y) ≫ k) he.symm
    _ = δ G A B ≫ t ≫ mu ≫ (CL).map projection := by
      have he := congrArg (fun k => k ≫ (CL).map projection)
        (nativeTensorChart_forward hfib d tc sk cof_cof cof_triv hcof loc dl X Y).symm
      simp only [Category.assoc] at he
      exact he
    _ = δ G A B ≫ t ≫ CGWH.localizedPointProductTensorFst loc ((CL).obj CX) ((CL).obj CY) :=
      congrArg (fun k => δ G A B ≫ t ≫ k)
        (CGWH.localizedPointProductTensor_projections loc CX CY).1.symm
    _ = _ := (congrArg (fun k => δ G A B ≫ k) hp).trans (Category.assoc _ _ _).symm

/-- The actual fst projection equation holds on arbitrary localized objects. -/
theorem chosenGeometric_map_fst (A B : E) :
    letI := hGM
    (G).map ((nativeLocalizedDiagramFst dl).app (A, B)) =
      δ G A B ≫ CGWH.localizedPointProductTensorFst loc ((G).obj A) ((G).obj B) := by
  let _ := hGM
  have h : Functor.whiskerRight (nativeLocalizedDiagramFst dl) G =
      cotensor ≫ Functor.whiskerLeft ((G).prod (G)) (targetFst loc) := by
    apply Localization.natTrans_ext ((DL).prod (DL)) (diagramWeak.prod diagramWeak)
    rintro ⟨X, Y⟩
    exact chosenGeometric_map_fst_onOriginal hfib d tc sk cof_cof cof_triv hcof loc dl X Y
  exact NatTrans.congr_app h (A, B)

omit [ModelCategory SSet.{v}] [diagramWeak.{v}.IsMonoidal] in
private theorem geometricComparison_project_snd (X Y : SimplicialObject SSet.{v}) :
    (geometricComparison.{u, v} X Y).hom ≫ Limits.prod.snd =
      (RR).map (CartesianMonoidalCategory.snd X Y) := by
  let _ := realizationMonoidal.{v}
  let _ := toCGWH_pointProductMonoidal.{u, v}
  have h := Functor.OplaxMonoidal.δ_snd (realization ⋙ SSet.toCGWH.{u, v}) X Y
  change ((F).map (δ realization X Y) ≫ δ SSet.toCGWH.{u, v} (realization.obj X)
    (realization.obj Y)) ≫ Limits.prod.snd = (RR).map (CartesianMonoidalCategory.snd X Y) at h
  rw [SSet.RealizationDiagonalGenerators.realizationMonoidal_δ, toCGWH_pointProduct_δ,
    ← geometricComparison_hom] at h
  exact h

private def targetSnd : tensor K ⟶ CategoryTheory.Prod.snd K K :=
  (CGWH.localizedPointSetProductIsoTensor loc).inv ≫ CGWH.localizedPointSetProductSnd (CL)

/-- On original pairs, the realized snd projection is the original projection in the unchanged
geometric tensor chart. -/
theorem chosenGeometric_map_snd_onOriginal (X Y : SimplicialObject SSet.{v}) :
    letI := hGM
    let A := (DL).obj X
    let B := (DL).obj Y
    (G).map ((nativeLocalizedDiagramSnd dl).app (A, B)) =
      δ G A B ≫ CGWH.localizedPointProductTensorSnd loc ((G).obj A) ((G).obj B) := by
  let _ := hGM
  let A := (DL).obj X
  let B := (DL).obj Y
  let p := CartesianMonoidalCategory.snd X Y
  let CX := (RR).obj X
  let CY := (RR).obj Y
  let projection : CX ⨯ CY ⟶ (RR).obj Y := Limits.prod.snd
  let c := (chart).hom.app Y
  let t := (chart).hom.app X ⊗ₘ (chart).hom.app Y
  let mu := (muC CX CY).hom
  let e := (geometricComparison.{u, v} X Y).hom
  have hn := (chart).hom.naturality p
  change (G).map ((DL).map p) ≫ (chart).hom.app Y =
    (chart).hom.app (X ⊗ Y) ≫ (CL).map ((RR).map p) at hn
  have hp := (targetSnd loc).naturality
    (((chart).hom.app X, (chart).hom.app Y) : ((G).obj A, (G).obj B) ⟶
      ((CL).obj CX, (CL).obj CY))
  change t ≫ CGWH.localizedPointProductTensorSnd loc ((CL).obj CX) ((CL).obj CY) =
    CGWH.localizedPointProductTensorSnd loc ((G).obj A) ((G).obj B) ≫ c at hp
  change (G).map ((nativeLocalizedDiagramSnd dl).app (A, B)) =
    δ G A B ≫ CGWH.localizedPointProductTensorSnd loc ((G).obj A) ((G).obj B)
  apply (cancel_mono c).mp
  calc
    _ = (G).map (muD X Y).hom ≫ (G).map ((DL).map p) ≫ c := by
      have hd := (nativeLocalizedDiagram_projections dl X Y).2
      rw [hd, Functor.map_comp, Category.assoc]
    _ = (G).map (muD X Y).hom ≫ (chart).hom.app (X ⊗ Y) ≫ (CL).map ((RR).map p) :=
      congrArg (fun k => (G).map (muD X Y).hom ≫ k) hn
    _ = (G).map (muD X Y).hom ≫ (chart).hom.app (X ⊗ Y) ≫ (CL).map e ≫ (CL).map projection := by
      have he : (CL).map e ≫ (CL).map projection = (CL).map ((RR).map p) :=
        ((CL).map_comp e projection).symm.trans
          (congrArg (fun k => (CL).map k) (geometricComparison_project_snd X Y))
      exact congrArg (fun k => (G).map (muD X Y).hom ≫ (chart).hom.app (X ⊗ Y) ≫ k) he.symm
    _ = δ G A B ≫ t ≫ mu ≫ (CL).map projection := by
      have he := congrArg (fun k => k ≫ (CL).map projection)
        (nativeTensorChart_forward hfib d tc sk cof_cof cof_triv hcof loc dl X Y).symm
      simp only [Category.assoc] at he
      exact he
    _ = δ G A B ≫ t ≫ CGWH.localizedPointProductTensorSnd loc ((CL).obj CX) ((CL).obj CY) :=
      congrArg (fun k => δ G A B ≫ t ≫ k)
        (CGWH.localizedPointProductTensor_projections loc CX CY).2.symm
    _ = _ := (congrArg (fun k => δ G A B ≫ k) hp).trans (Category.assoc _ _ _).symm

/-- The actual snd projection equation holds on arbitrary localized objects. -/
theorem chosenGeometric_map_snd (A B : E) :
    letI := hGM
    (G).map ((nativeLocalizedDiagramSnd dl).app (A, B)) =
      δ G A B ≫ CGWH.localizedPointProductTensorSnd loc ((G).obj A) ((G).obj B) := by
  let _ := hGM
  have h : Functor.whiskerRight (nativeLocalizedDiagramSnd dl) G =
      cotensor ≫ Functor.whiskerLeft ((G).prod (G)) (targetSnd loc) := by
    apply Localization.natTrans_ext ((DL).prod (DL)) (diagramWeak.prod diagramWeak)
    rintro ⟨X, Y⟩
    exact chosenGeometric_map_snd_onOriginal hfib d tc sk cof_cof cof_triv hcof loc dl X Y
  exact NatTrans.congr_app h (A, B)

/-- Applying the actual chosen functor to the source binary fan gives a binary product cone.
The apex comparison is the inverse tensorator of the same strong braided realization. -/
def chosenGeometric_nativeBinaryFanIsLimit (A B : E) :
    IsLimit (BinaryFan.mk ((G).map ((nativeLocalizedDiagramFst dl).app (A, B)))
      ((G).map ((nativeLocalizedDiagramSnd dl).app (A, B)))) := by
  let _ := hGM
  exact (CGWH.localizedPointProductTensorIsLimit loc ((G).obj A) ((G).obj B)).ofIsoLimit
    (BinaryFan.ext (Functor.Monoidal.μIso G A B).symm
      (chosenGeometric_map_fst hfib d tc sk cof_cof cof_triv hcof loc dl A B)
      (chosenGeometric_map_snd hfib d tc sk cof_cof cof_triv hcof loc dl A B)).symm

end SSet.DerivedNativeRealizationTensor
