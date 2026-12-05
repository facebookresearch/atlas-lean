/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SimplicialSet.CGWHGeometricRealizationMonoidal

/-!
# The comparison with the original chosen geometric bifunctors

The two actual factorization isomorphisms identify the old source and target lifts with the
composites of the new unary lift. The forward cotensorator is the same descended comparison.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u v wκ uH vH uD vD

open CategoryTheory Limits MorphismProperty MonoidalCategory HomotopicalAlgebra
open CategoryTheory.Functor.OplaxMonoidal (δ η)
open SSet.RealizationDiagonalGenerators
  (realization scalar unitDiagram realizationUnitIso ordinaryUnitIso realizationMonoidal
    geometricTensorIso geometricComparison geometricComparison_hom geometricTensorIso_hom_fst
    geometricTensorIso_hom_snd)
open scoped CategoryTheory.Prod CGWH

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
local notation "originalComparison" =>
  geometricOriginalPairIso hfib d tc sk cof_cof cof_triv hcof (CL)

/-- The source bridge is the actual outer counit followed by the tensor of both input counits. -/
def geometricTensorCounit (X Y : SimplicialObject SSet.{v}) :
    (geometricSource d (CL)).obj (X, Y) ≅ (P).obj (X ⊗ Y) :=
  localizedGeometricCounit hfib d tc sk cof_cof cof_triv hcof (CL) ((Q).obj X ⊗ (Q).obj Y) ≪≫
    Localization.isoOfHom (CL) (CGWH.weakHomotopyEquivalences.{u, v})
      ((F).map (realization.map ((q).app X ⊗ₘ (q).app Y))) (by
        exact toCGWH_map_weak_of_cofibrant hfib _
          ((weakEquivalence_iff _).mp (realization_tensor_map_weak d tc sk cof_cof cof_triv hcof
            ((q).app X) ((q).app Y) (counit_diagramWeak d X) (counit_diagramWeak d Y)))
          (coefficient_cofibrant hcof _) (coefficient_cofibrant hcof _))

local notation "bridge" => geometricTensorCounit hfib d tc sk cof_cof cof_triv hcof loc

/-- The source bridge on all original pairs, with the original generated maps. -/
def geometricTensorCounitNatIso : geometricSource d (CL) ≅ tensor _ ⋙ P :=
  NatIso.ofComponents (fun X => bridge X.1 X.2) (fun f => by
    let outer := Functor.whiskerLeft ((Q).prod (Q) ⋙ tensor _)
      (Functor.whiskerRight (q) P)
    let inner := Functor.whiskerRight (Functor.whiskerRight (NatTrans.prod (q) (q)) (tensor _)) P
    exact (outer ≫ inner).naturality f)

/-- The original source chart for applying the unary lift to a localized tensor. -/
def geometricUnaryTensorFac : (DL).prod (DL) ⋙ S ≅ tensor _ ⋙ P :=
  NatIso.ofComponents (fun X => (G).mapIso (muD X.1 X.2) ≪≫ (chart).app (X.1 ⊗ X.2))
    (fun f => by
      have h := Functor.Monoidal.map_tensor (DL) f.1 f.2
      change (DL).map (f.1 ⊗ₘ f.2) = (muD _ _).inv ≫
        ((DL).map f.1 ⊗ₘ (DL).map f.2) ≫ (muD _ _).hom at h
      have hc := (chart).hom.naturality (f.1 ⊗ₘ f.2)
      change (G).map ((DL).map (f.1 ⊗ₘ f.2)) ≫ (chart).hom.app _ =
        (chart).hom.app _ ≫ (P).map (f.1 ⊗ₘ f.2) at hc
      have hd := (congrArg (fun k => (muD _ _).hom ≫ k) h)
      simp only [Iso.hom_inv_id_assoc] at hd
      have hg := congrArg (fun k => (G).map k) hd.symm
      simp only [Functor.map_comp] at hg
      change (G).map ((DL).map f.1 ⊗ₘ (DL).map f.2) ≫
        ((G).map (muD _ _).hom ≫ (chart).hom.app _) =
        ((G).map (muD _ _).hom ≫ (chart).hom.app _) ≫ (P).map (f.1 ⊗ₘ f.2)
      rw [← Category.assoc, hg, Category.assoc, hc, Category.assoc])

/-- Identify the unary tensor source with the original chosen binary source before descent. -/
abbrev geometricUnarySourceFac : (DL).prod (DL) ⋙ S ≅ geometricSource d (CL) :=
  geometricUnaryTensorFac hfib d tc sk cof_cof cof_triv hcof loc dl ≪≫
    (geometricTensorCounitNatIso hfib d tc sk cof_cof cof_triv hcof loc).symm

/-- The target chart uses both unary factorizations and the exact CGWH product chart. -/
def geometricUnaryTargetFac : (DL).prod (DL) ⋙ T ≅ geometricTarget d (CL) :=
  NatIso.ofComponents
    (fun X => tensorIso ((facQ).app X.1) ((facQ).app X.2) ≪≫
      muC ((RR).obj ((Q).obj X.1)) ((RR).obj ((Q).obj X.2)))
    (fun f => by
      have h := (CGWH.productTensorFac loc).hom.naturality
        (((RR).map ((Q).map f.1), (RR).map ((Q).map f.2)) :
          ((RR).obj ((Q).obj _), (RR).obj ((Q).obj _)) ⟶
          ((RR).obj ((Q).obj _), (RR).obj ((Q).obj _)))
      have h₁ := (facQ).hom.naturality f.1
      have h₂ := (facQ).hom.naturality f.2
      change ((G).map ((DL).map f.1) ⊗ₘ (G).map ((DL).map f.2)) ≫
        (((facQ).hom.app _ ⊗ₘ (facQ).hom.app _) ≫ (muC _ _).hom) =
        (((facQ).hom.app _ ⊗ₘ (facQ).hom.app _) ≫ (muC _ _).hom) ≫
          (CL).map (Limits.prod.map ((RR).map ((Q).map f.1)) ((RR).map ((Q).map f.2)))
      change ((G).map ((DL).map f.1)) ≫ (facQ).hom.app _ =
        (facQ).hom.app _ ≫ (CL).map ((RR).map ((Q).map f.1)) at h₁
      change ((G).map ((DL).map f.2)) ≫ (facQ).hom.app _ =
        (facQ).hom.app _ ≫ (CL).map ((RR).map ((Q).map f.2)) at h₂
      change ((CL).map ((RR).map ((Q).map f.1)) ⊗ₘ (CL).map ((RR).map ((Q).map f.2))) ≫
        (muC _ _).hom = (muC _ _).hom ≫
          (CL).map (Limits.prod.map ((RR).map ((Q).map f.1)) ((RR).map ((Q).map f.2))) at h
      rw [tensorHom_comp_tensorHom_assoc, h₁, h₂, ← tensorHom_comp_tensorHom_assoc,
        Category.assoc]
      exact congrArg (fun k => ((facQ).hom.app _ ⊗ₘ (facQ).hom.app _) ≫ k) h)

local notation "sourceFac" => geometricUnarySourceFac hfib d tc sk cof_cof cof_triv hcof loc dl
local notation "targetFac" => geometricUnaryTargetFac hfib d tc sk cof_cof cof_triv hcof loc dl
local notation "sourceLift" => geometricSourceLift hfib d tc sk cof_cof cof_triv hcof (CL) (DL)
local notation "targetLift" => geometricTargetLift hfib d tc sk cof_cof cof_triv hcof (CL) (DL)
local notation "oldSourceFac" => geometricSourceFac hfib d tc sk cof_cof cof_triv hcof (CL) (DL)
local notation "oldTargetFac" => geometricTargetFac hfib d tc sk cof_cof cof_triv hcof (CL) (DL)
local notation "desc" => descendedGeometricComparison hfib d tc sk cof_cof cof_triv hcof (CL) (DL)
local notation "W₂" => diagramWeak.prod diagramWeak
local notation "L₂" => Functor.prod DL DL

/-- The comparison of the two actual sources supplied by the product localization. -/
def chosenGeometricSourceLink : S ≅ sourceLift := by
  letI : Localization.Lifting (L₂) W₂ (geometricSource d (CL)) S := ⟨sourceFac⟩
  exact Localization.liftNatIso (L₂) W₂ _ _ S sourceLift (Iso.refl (geometricSource d (CL)))

/-- The comparison of the two actual targets supplied by the product localization. -/
def chosenGeometricTargetLink : T ≅ targetLift := by
  letI : Localization.Lifting (L₂) W₂ (geometricTarget d (CL)) T := ⟨targetFac⟩
  exact Localization.liftNatIso (L₂) W₂ _ _ T targetLift (Iso.refl (geometricTarget d (CL)))

local notation "sLink" => chosenGeometricSourceLink hfib d tc sk cof_cof cof_triv hcof loc dl
local notation "tLink" => chosenGeometricTargetLink hfib d tc sk cof_cof cof_triv hcof loc dl

/-- The source link retains the original source factorization. -/
theorem chosenGeometricSourceLink_fac (X Y : SimplicialObject SSet.{v}) :
    (sLink).hom.app ((DL).obj X, (DL).obj Y) ≫ (oldSourceFac).hom.app (X, Y) =
      (sourceFac).hom.app (X, Y) := by
  let _ : Localization.Lifting (L₂) W₂ (geometricSource d (CL)) S := ⟨sourceFac⟩
  have h := Localization.liftNatTrans_app (L₂) W₂ _ _ S sourceLift
    (𝟙 (geometricSource d (CL))) (X, Y)
  change (sLink).hom.app ((DL).obj X, (DL).obj Y) =
    (sourceFac).hom.app (X, Y) ≫ 𝟙 _ ≫ (oldSourceFac).inv.app (X, Y) at h
  rw [h, Category.id_comp, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]

/-- The target link retains the original target factorization. -/
theorem chosenGeometricTargetLink_fac (X Y : SimplicialObject SSet.{v}) :
    (tLink).hom.app ((DL).obj X, (DL).obj Y) ≫ (oldTargetFac).hom.app (X, Y) =
      (targetFac).hom.app (X, Y) := by
  let _ : Localization.Lifting (L₂) W₂ (geometricTarget d (CL)) T := ⟨targetFac⟩
  have h := Localization.liftNatTrans_app (L₂) W₂ _ _ T targetLift
    (𝟙 (geometricTarget d (CL))) (X, Y)
  change (tLink).hom.app ((DL).obj X, (DL).obj Y) =
    (targetFac).hom.app (X, Y) ≫ 𝟙 _ ≫ (oldTargetFac).inv.app (X, Y) at h
  rw [h, Category.id_comp, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]

omit [ModelCategory SSet.{v}] [diagramWeak.{v}.IsMonoidal] in
private theorem oplaxTensorChartEquation {C E : Type*} [Category* C] [Category* E]
    [MonoidalCategory C] [MonoidalCategory E] {J K : C ⥤ E} [J.Monoidal] [K.Monoidal]
    (a : J ⟶ K) [a.IsMonoidal] (X Y : C) :
    δ J X Y ≫ (a.app X ⊗ₘ a.app Y) = a.app (X ⊗ Y) ≫ δ K X Y := by
  apply (cancel_epi (Functor.LaxMonoidal.μ J X Y)).mp
  apply (cancel_mono (Functor.LaxMonoidal.μ K X Y)).mp
  simpa only [Category.assoc, Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.δ_μ,
    Category.comp_id] using (NatTrans.IsMonoidal.tensor (τ := a) X Y).symm

omit [ModelCategory SSet.{v}] [diagramWeak.{v}.IsMonoidal] in
private theorem oplaxUnitChartEquation {C E : Type*} [Category* C] [Category* E]
    [MonoidalCategory C] [MonoidalCategory E] {J K : C ⥤ E} [J.Monoidal] [K.Monoidal]
    (a : J ⟶ K) [a.IsMonoidal] : η J = a.app (𝟙_ C) ≫ η K := by
  apply (cancel_epi (Functor.LaxMonoidal.ε J)).mp
  simp only [NatTrans.IsMonoidal.unit_assoc, Functor.Monoidal.ε_η]

/-- The global cotensorator is the original unreplaced comparison in its native chart. -/
theorem chosenGeometricNativeTensorChart (X Y : SimplicialObject SSet.{v}) :
    letI := hGM
    (G).map (muD X Y).inv ≫ δ G ((DL).obj X) ((DL).obj Y) ≫
        ((chart).hom.app X ⊗ₘ (chart).hom.app Y) ≫ (muC ((RR).obj X) ((RR).obj Y)).hom =
      (chart).hom.app (X ⊗ Y) ≫ (CL).map (geometricComparison X Y).hom := by
  let _ := hGM
  let _ := realizationMonoidal.{v}
  let _ := toCGWH_pointProductMonoidal.{u, v}
  let _ := chosenGeometricNativeChart_isMonoidal hfib d tc sk cof_cof cof_triv hcof loc dl
  have h := oplaxTensorChartEquation (chart).hom X Y
  change ((G).map (muD X Y).inv ≫ δ G ((DL).obj X) ((DL).obj Y)) ≫
      ((chart).hom.app X ⊗ₘ (chart).hom.app Y) =
    (chart).hom.app (X ⊗ Y) ≫ ((CL).map ((F).map (δ realization X Y)) ≫
      (CL).map (δ SSet.toCGWH.{u, v} (realization.obj X) (realization.obj Y)) ≫
        (muC ((RR).obj X) ((RR).obj Y)).inv) at h
  rw [SSet.RealizationDiagonalGenerators.realizationMonoidal_δ, toCGWH_pointProduct_δ,
    ← (CL).map_comp_assoc, ← geometricComparison_hom] at h
  simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using
    congrArg (fun k => k ≫ (muC ((RR).obj X) ((RR).obj Y)).hom) h

/-- The unit of the actual lift is the original constant zero simplex with its realized counit. -/
theorem chosenGeometricRealization_unit_chart :
    letI := hGM
    η G = (facQ).hom.app unitDiagram.{v} ≫ (CL).map (chosenGeometricUnitMap d) := by
  let _ := hGM
  let _ := realizationMonoidal.{v}
  let _ := toCGWH_pointProductMonoidal.{u, v}
  let _ := chosenGeometricNativeChart_isMonoidal hfib d tc sk cof_cof cof_triv hcof loc dl
  have h := oplaxUnitChartEquation (chart).hom
  let j := diagramUnitIso.{v}.hom
  change (G).map ((DL).map j) ≫ η G =
    (chart).hom.app (𝟙_ _) ≫ ((CL).map ((F).map ordinaryUnitIso.{v}.hom) ≫
      (CL).map (η SSet.toCGWH.{u, v}) ≫ 𝟙 _) at h
  rw [← (CL).map_comp_assoc] at h
  have hn := (chart).hom.naturality j
  change (G).map ((DL).map j) ≫ (chart).hom.app unitDiagram.{v} =
    (chart).hom.app (𝟙_ _) ≫ (CL).map ((F).map (realization.map j)) at hn
  apply (cancel_epi ((G).map ((DL).map j))).mp
  calc
    _ = (chart).hom.app (𝟙_ _) ≫ (CL).map (((F).map ordinaryUnitIso.{v}.hom) ≫
        geometricUnitToPoint.{u, v}.hom) := by
      rw [h, Category.comp_id, toCGWH_pointProduct_η]
    _ = (G).map ((DL).map j) ≫ (chart).hom.app unitDiagram.{v} ≫
        (CL).map ((F).map realizationUnitIso.{v}.hom ≫ geometricUnitToPoint.{u, v}.hom) := by
      change (chart).hom.app (𝟙_ _) ≫ (CL).map ((F).map
        (realization.map j ≫ realizationUnitIso.{v}.hom) ≫ geometricUnitToPoint.{u, v}.hom) = _
      rw [(F).map_comp, Category.assoc, (CL).map_comp, ← Category.assoc, ← hn, Category.assoc]
    _ = _ := by
      change _ ≫ ((facQ).hom.app unitDiagram.{v} ≫
        (CL).map ((F).map (realization.map ((q).app unitDiagram.{v})))) ≫ _ = _
      rw [chosenGeometricUnitMap, chosenUnitMap]
      simp only [Functor.map_comp, Category.assoc]

omit [ModelCategory SSet.{v}] [diagramWeak.{v}.IsMonoidal] in
private theorem geometricProductChart_naturality {A A' B B' : CGWH.{u, v}}
    (f : A ⟶ A') (g : B ⟶ B') :
    ((CL).map f ⊗ₘ (CL).map g) ≫ (muC A' B').hom =
      (muC A B).hom ≫ (CL).map (Limits.prod.map f g) :=
  (CGWH.productTensorFac loc).hom.naturality ((f, g) : (A, B) ⟶ (A', B'))

/-- The actual forward cotensorator, conjugated by the two charts, is the previously
constructed comparison with its outer and two input counits. -/
theorem chosenGeometricTensor_inCharts (X Y : SimplicialObject SSet.{v}) :
    letI := hGM
    δ G ((DL).obj X) ((DL).obj Y) ≫ (targetFac).hom.app (X, Y) =
      (sourceFac).hom.app (X, Y) ≫
        (localizedGeometricComparison hfib d tc sk cof_cof cof_triv hcof (CL) X Y).hom := by
  let _ := hGM
  let qx := localizedGeometricCounit hfib d tc sk cof_cof cof_triv hcof (CL) X
  let qy := localizedGeometricCounit hfib d tc sk cof_cof cof_triv hcof (CL) Y
  let m0 := muC ((RR).obj ((Q).obj X)) ((RR).obj ((Q).obj Y))
  let m1 := muC ((RR).obj X) ((RR).obj Y)
  let post := (CL).map (geometricInnerCounits d X Y)
  have hm : (qx.hom ⊗ₘ qy.hom) ≫ m1.hom = m0.hom ≫ post :=
    geometricProductChart_naturality loc ((RR).map ((q).app X)) ((RR).map ((q).app Y))
  have hp : post = m0.inv ≫ (qx.hom ⊗ₘ qy.hom) ≫ m1.hom := (m0.eq_inv_comp).2 hm.symm
  let _ : IsIso post := hp ▸ inferInstanceAs
    (IsIso (m0.inv ≫ (qx.hom ⊗ₘ qy.hom) ≫ m1.hom))
  have ht : (targetFac).hom.app (X, Y) ≫ post =
      ((chart).hom.app X ⊗ₘ (chart).hom.app Y) ≫ m1.hom := by
    change (((facQ).hom.app X ⊗ₘ (facQ).hom.app Y) ≫ m0.hom) ≫ post =
      (((facQ).hom.app X ≫ qx.hom) ⊗ₘ ((facQ).hom.app Y ≫ qy.hom)) ≫ m1.hom
    rw [Category.assoc, ← hm, tensorHom_comp_tensorHom_assoc]
  have hs : (sourceFac).hom.app (X, Y) =
      (G).map (muD X Y).hom ≫ (chart).hom.app (X ⊗ Y) ≫ (bridge X Y).inv := by
    exact Category.assoc _ _ _
  have hc : (localizedGeometricComparison hfib d tc sk cof_cof cof_triv hcof (CL) X Y).hom ≫
      post = (bridge X Y).hom ≫ (CL).map (geometricComparison X Y).hom := by
    rw [localizedGeometricComparison_hom_forward]
    have h := congrArg (fun f => (CL).map f) (geometricForward_counits.{u, v} d X Y)
    change (CL).map (geometricForward d X Y) ≫ post =
      (((CL).map ((F).map (realization.map ((q).app ((Q).obj X ⊗ (Q).obj Y)))) ≫
        (CL).map ((F).map (realization.map ((q).app X ⊗ₘ (q).app Y))))) ≫
          (CL).map (geometricComparison X Y).hom
    simp only [Functor.map_comp, Category.assoc] at h ⊢
    exact h
  apply (cancel_mono post).mp
  rw [Category.assoc, ht, Category.assoc, hc, hs]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  have h := chosenGeometricNativeTensorChart hfib d tc sk cof_cof cof_triv hcof loc dl X Y
  have hh := congrArg (fun k => (G).map (muD X Y).hom ≫ k) h
  have he := Iso.hom_inv_id_assoc ((G).mapIso (muD X Y))
    (δ G ((DL).obj X) ((DL).obj Y) ≫ ((chart).hom.app X ⊗ₘ (chart).hom.app Y) ≫ m1.hom)
  exact he.symm.trans hh

/-- The actual forward tensor comparison as a natural transformation on all localized pairs. -/
def chosenGeometricCotensorator : S ⟶ T := by
  letI := hGM
  exact {
    app := fun X => δ G X.1 X.2
    naturality := fun _ _ f => (Functor.OplaxMonoidal.δ_natural G f.1 f.2).symm }

/-- The actual forward tensor comparison is the same descended comparison on arbitrary localized
pairs, identified by the proved links between the two source and target lifts. -/
theorem chosenGeometricCotensorator_eq_descended :
    chosenGeometricCotensorator hfib d tc sk cof_cof cof_triv hcof loc dl =
      (sLink).hom ≫ (desc).hom ≫ (tLink).inv := by
  apply Localization.natTrans_ext (L₂) W₂
  rintro ⟨X, Y⟩
  let A := ((DL).obj X, (DL).obj Y)
  let _ := hGM
  apply (cancel_mono ((targetFac).hom.app (X, Y))).mp
  change δ G A.1 A.2 ≫ (targetFac).hom.app (X, Y) =
    ((sLink).hom.app A ≫ (desc).hom.app A ≫ (tLink).inv.app A) ≫
      (targetFac).hom.app (X, Y)
  have hS := chosenGeometricSourceLink_fac hfib d tc sk cof_cof cof_triv hcof loc dl X Y
  have hT := chosenGeometricTargetLink_fac hfib d tc sk cof_cof cof_triv hcof loc dl X Y
  have hD := descendedGeometricComparison_hom_app hfib d tc sk cof_cof cof_triv hcof (CL) (DL) X Y
  calc
    _ = (sourceFac).hom.app (X, Y) ≫
        (localizedGeometricComparison hfib d tc sk cof_cof cof_triv hcof (CL) X Y).hom :=
      chosenGeometricTensor_inCharts hfib d tc sk cof_cof cof_triv hcof loc dl X Y
    _ = _ := by
      dsimp only [A]
      rw [← hS, ← hT, hD]
      simp only [Category.assoc, Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app]
      exact congrArg (fun k => (sLink).hom.app ((DL).obj X, (DL).obj Y) ≫
        (oldSourceFac).hom.app (X, Y) ≫ k) (Category.comp_id _).symm

/-- The inverse tensorator is the inverse of the same descended comparison on all pairs. -/
theorem chosenGeometricTensorator_eq_descended (A B : LocalizedDiagramTensor dl) :
    letI := hGM
    Functor.LaxMonoidal.μ G A B =
      (tLink).hom.app (A, B) ≫ (desc).inv.app (A, B) ≫ (sLink).inv.app (A, B) := by
  let _ := hGM
  have h := NatTrans.congr_app
    (chosenGeometricCotensorator_eq_descended hfib d tc sk cof_cof cof_triv hcof loc dl) (A, B)
  change δ G A B = (sLink).hom.app (A, B) ≫ (desc).hom.app (A, B) ≫
    (tLink).inv.app (A, B) at h
  apply (cancel_epi (δ G A B)).mp
  rw [Functor.Monoidal.δ_μ, h]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc, Iso.hom_inv_id_app_assoc,
    Iso.hom_inv_id_app]
  rfl

/-- Both original product projections are retained, with the original chosen tensor source. -/
theorem chosenGeometricCotensorator_projections (X Y : SimplicialObject SSet.{v}) :
    letI := hGM
    (δ G ((DL).obj X) ((DL).obj Y) ≫ (targetFac).hom.app (X, Y) ≫
        (CL).map Limits.prod.fst =
      (sourceFac).hom.app (X, Y) ≫
        (localizedGeometricComparison hfib d tc sk cof_cof cof_triv hcof (CL) X Y).hom ≫
          (CL).map Limits.prod.fst) ∧
    (δ G ((DL).obj X) ((DL).obj Y) ≫ (targetFac).hom.app (X, Y) ≫
        (CL).map Limits.prod.snd =
      (sourceFac).hom.app (X, Y) ≫
        (localizedGeometricComparison hfib d tc sk cof_cof cof_triv hcof (CL) X Y).hom ≫
          (CL).map Limits.prod.snd) := by
  let _ := hGM
  have h := chosenGeometricTensor_inCharts hfib d tc sk cof_cof cof_triv hcof loc dl X Y
  constructor
  · have hp := congrArg (fun k => k ≫ (CL).map (Limits.prod.fst :
      ((RR).obj ((Q).obj X) ⨯ (RR).obj ((Q).obj Y)) ⟶ (RR).obj ((Q).obj X))) h
    simp only [Category.assoc] at hp
    exact hp
  · have hp := congrArg (fun k => k ≫ (CL).map (Limits.prod.snd :
      ((RR).obj ((Q).obj X) ⨯ (RR).obj ((Q).obj Y)) ⟶ (RR).obj ((Q).obj Y))) h
    simp only [Category.assoc] at hp
    exact hp

/-- The new tensorator in the old charts obeys the checked swap with the original chosen maps. -/
theorem chosenGeometricTensor_swap_inCharts (X Y : SimplicialObject SSet.{v}) :
    letI := hGM
    δ G ((DL).obj X) ((DL).obj Y) ≫ (targetFac).hom.app (X, Y) ≫
        (CL).map (geometricChosenTargetSwap d X Y).hom =
      (sourceFac).hom.app (X, Y) ≫ (CL).map (geometricChosenSourceSwap d X Y) ≫
        (localizedGeometricComparison hfib d tc sk cof_cof cof_triv hcof (CL) Y X).hom := by
  let _ := hGM
  have h := chosenGeometricTensor_inCharts hfib d tc sk cof_cof cof_triv hcof loc dl X Y
  have h' := congrArg (fun f => (CL).map f) (geometricForward_braiding.{u, v} d X Y)
  simp only [Functor.map_comp] at h'
  calc
    _ = (sourceFac).hom.app (X, Y) ≫
        (localizedGeometricComparison hfib d tc sk cof_cof cof_triv hcof (CL) X Y).hom ≫
        (CL).map (geometricChosenTargetSwap d X Y).hom := by
      have he := congrArg (fun k => k ≫ (CL).map (geometricChosenTargetSwap d X Y).hom) h
      simp only [Category.assoc] at he
      exact he
    _ = _ := by
      rw [localizedGeometricComparison_hom_forward, localizedGeometricComparison_hom_forward]
      exact congrArg (fun k => (sourceFac).hom.app (X, Y) ≫ k) h'

end SSet.DerivedNativeRealizationTensor
