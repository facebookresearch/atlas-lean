/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SimplicialSet.CGWHChosenRealizationLeftUnit

/-!
# Associativity of the descended native geometric comparison

The actual CGWH product associator compares the two parenthesizations of the geometric
tensor charts, as seen on all three projections. The two nested chosen comparisons then
agree using the original diagram associator and the realized outer and inner counit bridges.
This is a law on the specified representatives, without choosing a product in the localization.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u v wκ uH vH uD vD

open CategoryTheory Limits MorphismProperty MonoidalCategory HomotopicalAlgebra
open SSet.RealizationDiagonalGenerators
  (realization scalar geometricTensorIso geometricTensorIso_natural
    geometricTensorIso_hom_fst geometricTensorIso_hom_fst_assoc
    geometricTensorIso_hom_snd geometricTensorIso_hom_snd_assoc comparison_associativity)

namespace SSet.DerivedNativeRealizationTensor

local notation "F" => SSet.toCGWH
local notation "c" => SSet.RealizationDiagonalGenerators.comparison

/-- The two original geometric tensorators in left-associated order. -/
def geometricLeftTensor (A B C : SSet.{v}) :
    SSet.toCGWH.{u, v}.obj ((A ⊗ B) ⊗ C) ⟶ ((F).obj A ⨯ (F).obj B) ⨯ (F).obj C :=
  (geometricTensorIso (A ⊗ B) C).hom ≫
    Limits.prod.map (geometricTensorIso A B).hom (𝟙 ((F).obj C))

/-- The two original geometric tensorators in right-associated order. -/
def geometricRightTensor (A B C : SSet.{v}) :
    SSet.toCGWH.{u, v}.obj (A ⊗ B ⊗ C) ⟶ (F).obj A ⨯ (F).obj B ⨯ (F).obj C :=
  (geometricTensorIso A (B ⊗ C)).hom ≫
    Limits.prod.map (𝟙 ((F).obj A)) (geometricTensorIso B C).hom

/-- The original CGWH product associator compares the geometric tensorators, checked on all
three original projections. -/
theorem geometricTensor_associativity (A B C : SSet.{v}) :
    geometricLeftTensor.{u, v} A B C ≫
        (Limits.prod.associator ((F).obj A) ((F).obj B) ((F).obj C)).hom =
      (F).map (α_ A B C).hom ≫ geometricRightTensor.{u, v} A B C := by
  refine Limits.prod.hom_ext ?_ (Limits.prod.hom_ext ?_ ?_)
  all_goals
    simp [geometricLeftTensor, geometricRightTensor, Limits.prod.associator,
      geometricTensorIso_hom_fst, geometricTensorIso_hom_snd,
      geometricTensorIso_hom_fst_assoc, geometricTensorIso_hom_snd_assoc, ← Functor.map_comp]

private theorem geometricTensor_leftFactor {L A B C : SSet.{v}} (f : L ⟶ A ⊗ B) :
    (geometricTensorIso.{u, v} L C).hom ≫
        Limits.prod.map ((F).map f ≫ (geometricTensorIso A B).hom) (𝟙 ((F).obj C)) =
      (F).map (f ▷ C) ≫ geometricLeftTensor.{u, v} A B C := by
  have h := geometricTensorIso_natural.{u, v} f (𝟙 C)
  rw [(F).map_id, tensorHom_id] at h
  rw [Limits.prod.map_comp_id]
  simpa only [geometricLeftTensor, Category.assoc] using congrArg
    (fun k => k ≫ Limits.prod.map (geometricTensorIso.{u, v} A B).hom (𝟙 ((F).obj C))) h.symm

private theorem geometricTensor_rightFactor {R A B C : SSet.{v}} (f : R ⟶ B ⊗ C) :
    (geometricTensorIso.{u, v} A R).hom ≫
        Limits.prod.map (𝟙 ((F).obj A)) ((F).map f ≫ (geometricTensorIso B C).hom) =
      (F).map (A ◁ f) ≫ geometricRightTensor.{u, v} A B C := by
  have h := geometricTensorIso_natural.{u, v} (𝟙 A) f
  rw [(F).map_id, id_tensorHom] at h
  rw [Limits.prod.map_id_comp]
  simpa only [geometricRightTensor, Category.assoc] using congrArg
    (fun k => k ≫ Limits.prod.map (𝟙 ((F).obj A)) (geometricTensorIso.{u, v} B C).hom) h.symm

local notation "nativeLeft" => fun A B C => c (A ⊗ B) C ≫ (c A B ▷ realization.obj C)
local notation "nativeRight" => fun A B C => c A (B ⊗ C) ≫ (realization.obj A ◁ c B C)

/-- The two iterated native coend routes satisfy associativity after geometric realization. -/
theorem geometricOriginalTriple (A B C : SimplicialObject SSet.{v}) :
    SSet.toCGWH.{u, v}.map (nativeLeft A B C) ≫
        geometricLeftTensor (realization.obj A) (realization.obj B) (realization.obj C) ≫
        (Limits.prod.associator ((F).obj (realization.obj A)) ((F).obj (realization.obj B))
          ((F).obj (realization.obj C))).hom =
      (F).map (realization.map (α_ A B C).hom) ≫ (F).map (nativeRight A B C) ≫
        geometricRightTensor (realization.obj A) (realization.obj B) (realization.obj C) := by
  rw [geometricTensor_associativity, ← (F).map_comp_assoc, ← (F).map_comp_assoc]
  exact congrArg
    (fun k => SSet.toCGWH.{u, v}.map k ≫
      geometricRightTensor (realization.obj A) (realization.obj B) (realization.obj C))
    (by simpa only [Category.assoc] using comparison_associativity A B C)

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

/-- The two chosen comparisons on the left route use the two actual left bridge counits. -/
theorem geometricChosenLeftRoute (X Y Z : SimplicialObject SSet.{v}) :
    let A := (Q).obj X
    let B := (Q).obj Y
    let C := (Q).obj Z
    geometricForward.{u, v} d (A ⊗ B) Z ≫
        Limits.prod.map (geometricForward d X Y) (𝟙 ((F).obj (realization.obj C))) =
      (F).map (leftBridge d A B C) ≫ (F).map (nativeLeft A B C) ≫
        geometricLeftTensor (realization.obj A) (realization.obj B) (realization.obj C) := by
  dsimp only
  rw [geometricForward, geometricForward, Category.assoc, geometricTensor_leftFactor,
    ← (F).map_comp_assoc, leftRoute_eq, (F).map_comp_assoc]

/-- The two chosen comparisons on the right route use the two actual right bridge counits. -/
theorem geometricChosenRightRoute (X Y Z : SimplicialObject SSet.{v}) :
    let A := (Q).obj X
    let B := (Q).obj Y
    let C := (Q).obj Z
    geometricForward.{u, v} d X (B ⊗ C) ≫
        Limits.prod.map (𝟙 ((F).obj (realization.obj A))) (geometricForward d Y Z) =
      (F).map (rightBridge d A B C) ≫ (F).map (nativeRight A B C) ≫
        geometricRightTensor (realization.obj A) (realization.obj B) (realization.obj C) := by
  dsimp only
  rw [geometricForward, geometricForward, Category.assoc, geometricTensor_rightFactor,
    ← (F).map_comp_assoc, rightRoute_eq, (F).map_comp_assoc]

variable {H : Type uH} [Category.{vH} H] (loc : CGWH.{u, v} ⥤ H)
  [loc.IsLocalization (CGWH.weakHomotopyEquivalences.{u, v})]

/-- Localize the actual geometric left bridge, retaining both chosen replacement counits. -/
def localizedGeometricLeftBridge (A B C : SimplicialObject SSet.{v}) :
    loc.obj ((F).obj (realization.obj ((Q).obj ((Q).obj (A ⊗ B) ⊗ C)))) ≅
      loc.obj ((F).obj (realization.obj ((A ⊗ B) ⊗ C))) :=
  Localization.isoOfHom loc CGWH.weakHomotopyEquivalences ((F).map (leftBridge d A B C))
    (toCGWH_map_weak_of_cofibrant hfib _
      ((weakEquivalence_iff _).mp (leftBridge_weak d tc sk cof_cof cof_triv hcof A B C))
      (coefficient_cofibrant hcof _) (coefficient_cofibrant hcof _))

/-- Localize the actual geometric right bridge, retaining both chosen replacement counits. -/
def localizedGeometricRightBridge (A B C : SimplicialObject SSet.{v}) :
    loc.obj ((F).obj (realization.obj ((Q).obj (A ⊗ (Q).obj (B ⊗ C))))) ≅
      loc.obj ((F).obj (realization.obj (A ⊗ B ⊗ C))) :=
  Localization.isoOfHom loc CGWH.weakHomotopyEquivalences ((F).map (rightBridge d A B C))
    (toCGWH_map_weak_of_cofibrant hfib _
      ((weakEquivalence_iff _).mp (rightBridge_weak d tc sk cof_cof cof_triv hcof A B C))
      (coefficient_cofibrant hcof _) (coefficient_cofibrant hcof _))

variable {D : Type uD} [Category.{vD} D] (dl : SimplicialObject SSet.{v} ⥤ D)
  [dl.IsLocalization diagramWeak]

local notation "sFac" => geometricSourceFac hfib d tc sk cof_cof cof_triv hcof loc dl
local notation "tFac" => geometricTargetFac hfib d tc sk cof_cof cof_triv hcof loc dl
local notation "desc" => descendedGeometricComparison hfib d tc sk cof_cof cof_triv hcof loc dl

/-- Read the exact descended component using both of its original factorization maps. -/
def geometricInCharts (X Y : SimplicialObject SSet.{v}) :
    (geometricSource d loc).obj (X, Y) ⟶ (geometricTarget d loc).obj (X, Y) :=
  (sFac).inv.app (X, Y) ≫ (desc).hom.app (dl.obj X, dl.obj Y) ≫ (tFac).hom.app (X, Y)

/-- The map in the chosen charts is exactly localization of the original geometric comparison. -/
theorem geometricInCharts_eq (X Y : SimplicialObject SSet.{v}) :
    geometricInCharts hfib d tc sk cof_cof cof_triv hcof loc dl X Y =
      loc.map (geometricForward d X Y) := by
  rw [geometricInCharts, descendedGeometricComparison_hom_app]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app]
  exact (Category.comp_id _).trans
    (localizedGeometricComparison_hom_forward hfib d tc sk cof_cof cof_triv hcof loc X Y)

/-- The two nested geometric routes agree using the original associators and the actual
counits. Each outer comparison is the exact descended map in its two factorization charts;
the product of each inner comparison with an identity is taken before localization. -/
theorem descendedGeometricComparison_associativity (X Y Z : SimplicialObject SSet.{v}) :
    let A := (Q).obj X
    let B := (Q).obj Y
    let C := (Q).obj Z
    let a := (F).obj (realization.obj A)
    let b := (F).obj (realization.obj B)
    let c₀ := (F).obj (realization.obj C)
    (localizedGeometricLeftBridge hfib d tc sk cof_cof cof_triv hcof loc A B C).inv ≫
      geometricInCharts hfib d tc sk cof_cof cof_triv hcof loc dl (A ⊗ B) Z ≫
      loc.map (Limits.prod.map (geometricForward d X Y) (𝟙 c₀)) ≫
      loc.map (Limits.prod.associator a b c₀).hom =
    loc.map ((F).map (realization.map (α_ A B C).hom)) ≫
      (localizedGeometricRightBridge hfib d tc sk cof_cof cof_triv hcof loc A B C).inv ≫
      geometricInCharts hfib d tc sk cof_cof cof_triv hcof loc dl X (B ⊗ C) ≫
      loc.map (Limits.prod.map (𝟙 a) (geometricForward d Y Z)) := by
  let A := (Q).obj X
  let B := (Q).obj Y
  let C := (Q).obj Z
  let el := localizedGeometricLeftBridge hfib d tc sk cof_cof cof_triv hcof loc A B C
  let er := localizedGeometricRightBridge hfib d tc sk cof_cof cof_triv hcof loc A B C
  let pl := Limits.prod.map (geometricForward d X Y) (𝟙 ((F).obj (realization.obj C)))
  let pr := Limits.prod.map (𝟙 ((F).obj (realization.obj A))) (geometricForward d Y Z)
  let cl := geometricLeftTensor (realization.obj A) (realization.obj B) (realization.obj C)
  let cr := geometricRightTensor (realization.obj A) (realization.obj B) (realization.obj C)
  let al := (Limits.prod.associator ((F).obj (realization.obj A)) ((F).obj (realization.obj B))
    ((F).obj (realization.obj C))).hom
  let ar := (F).map (realization.map (α_ A B C).hom)
  have hl : el.inv ≫ loc.map (geometricForward d (A ⊗ B) Z) ≫ loc.map pl =
      loc.map ((F).map (nativeLeft A B C) ≫ cl) := by
    rw [← loc.map_comp, geometricChosenLeftRoute, loc.map_comp]
    change el.inv ≫ el.hom ≫ _ = _
    exact Iso.inv_hom_id_assoc _ _
  have hr : er.inv ≫ loc.map (geometricForward d X (B ⊗ C)) ≫ loc.map pr =
      loc.map ((F).map (nativeRight A B C) ≫ cr) := by
    rw [← loc.map_comp, geometricChosenRightRoute, loc.map_comp]
    change er.inv ≫ er.hom ≫ _ = _
    exact Iso.inv_hom_id_assoc _ _
  dsimp only
  rw [geometricInCharts_eq, geometricInCharts_eq]
  calc
    _ = (el.inv ≫ loc.map (geometricForward d (A ⊗ B) Z) ≫ loc.map pl) ≫ loc.map al := by
      simp only [Category.assoc]
      rfl
    _ = loc.map ((F).map (nativeLeft A B C) ≫ cl) ≫ loc.map al :=
      congrArg (fun k => k ≫ loc.map al) hl
    _ = loc.map ar ≫ loc.map ((F).map (nativeRight A B C) ≫ cr) := by
      rw [← loc.map_comp, ← loc.map_comp, Category.assoc]
      exact congrArg (fun k => loc.map k) (geometricOriginalTriple.{u, v} A B C)
    _ = _ := congrArg (fun k => loc.map ar ≫ k) hr.symm

end SSet.DerivedNativeRealizationTensor
