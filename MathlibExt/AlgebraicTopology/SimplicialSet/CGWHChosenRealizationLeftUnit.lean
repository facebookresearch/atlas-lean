/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SimplicialSet.CGWHChosenRealizationRightUnit
public import MathlibExt.AlgebraicTopology.SimplicialSet.DerivedNativeRealizationLeftUnit

/-!
# The left unit of the descended native geometric comparison

Use the original constant zero simplex and the same native CGWH point as in the right unit.
The point-set left unitor is the second product projection. The exact outer and left-tensored
unit replacement counits give the bridge for the original descended comparison.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u v wκ uH vH uD vD

open CategoryTheory Limits MorphismProperty MonoidalCategory HomotopicalAlgebra
open SSet.RealizationDiagonalGenerators
  (realization scalar unitDiagram leftUnitMap geometricTensorIso geometricTensorIso_natural
    geometricTensorIso_hom_snd)

namespace SSet.DerivedNativeRealizationTensor

local notation "F" => SSet.toCGWH

/-- The left unitor for the original CGWH product with its native point. -/
def cgwhPointLeftUnitor (A : CGWH.{u, v}) : CGWH.point ⨯ A ≅ A where
  hom := Limits.prod.snd
  inv := Limits.prod.lift (CGWH.point_isTerminal.from A) (𝟙 A)
  hom_inv_id := by
    apply Limits.prod.hom_ext
    · exact CGWH.point_isTerminal.hom_ext _ _
    · simp
  inv_hom_id := by simp

/-- The left unit equation for the original geometric tensorator and a map into the simplicial
unit, using the literal second projection of the CGWH product. -/
theorem geometricTensor_left_unit (K A : SSet.{v}) (f : K ⟶ 𝟙_ SSet.{v}) :
    (geometricTensorIso.{u, v} K A).hom ≫
      Limits.prod.map ((F).map f ≫ geometricUnitToPoint.{u, v}.hom)
        (𝟙 (SSet.toCGWH.{u, v}.obj A)) ≫
      (cgwhPointLeftUnitor ((F).obj A)).hom =
    (F).map ((f ▷ A) ≫ (λ_ A).hom) := by
  have h := geometricTensorIso_natural.{u, v} f (𝟙 A)
  rw [(F).map_id, tensorHom_id] at h
  calc
    _ = (geometricTensorIso.{u, v} K A).hom ≫
        Limits.prod.map ((F).map f) (𝟙 (SSet.toCGWH.{u, v}.obj A)) ≫ Limits.prod.snd := by
      simp only [cgwhPointLeftUnitor, Limits.prod.map_snd, Category.comp_id]
    _ = (F).map (f ▷ A) ≫ (geometricTensorIso.{u, v} (𝟙_ SSet.{v}) A).hom ≫
        Limits.prod.snd := by
      simpa only [Category.assoc] using congrArg
        (fun k => k ≫ (Limits.prod.snd : (F).obj (𝟙_ SSet.{v}) ⨯ (F).obj A ⟶ _)) h.symm
    _ = _ := by
      rw [geometricTensorIso_hom_snd, ← CartesianMonoidalCategory.leftUnitor_hom, (F).map_comp]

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

/-- The chosen point-set left unit route through the original geometric tensorator. -/
theorem geometricForward_leftUnit (X : SimplicialObject SSet.{v}) :
    let A := SSet.toCGWH.{u, v}.obj (realization.obj ((Q).obj X))
    geometricForward d unitDiagram.{v} X ≫ Limits.prod.map (chosenGeometricUnitMap d) (𝟙 A) ≫
      (cgwhPointLeftUnitor A).hom =
    (F).map (leftUnitBridge d X ≫ realization.map (leftUnitMap ((Q).obj X))) := by
  dsimp only
  rw [geometricForward, Category.assoc, chosenGeometricUnitMap]
  rw [geometricTensor_left_unit, ← (F).map_comp]
  exact congrArg (fun k => SSet.toCGWH.{u, v}.map k) (leftUnitRoute_eq d X)

include hfib tc sk cof_cof cof_triv hcof in
/-- The actual outer and left-tensored unit counits form a weak geometric bridge. -/
theorem geometricLeftUnitBridge_weak (X : SimplicialObject SSet.{v}) :
    CGWH.weakHomotopyEquivalences.{u, v} (SSet.toCGWH.{u, v}.map (leftUnitBridge d X)) :=
  toCGWH_map_weak_of_cofibrant hfib _
    ((weakEquivalence_iff _).mp (leftUnitBridge_weak d tc sk cof_cof cof_triv hcof X))
    (coefficient_cofibrant hcof _) (coefficient_cofibrant hcof _)

variable {H : Type uH} [Category.{vH} H] (loc : CGWH.{u, v} ⥤ H)
  [loc.IsLocalization (CGWH.weakHomotopyEquivalences.{u, v})]

/-- Invert the actual realized left bridge in the native CGWH localization. -/
def localizedGeometricLeftUnitBridge (X : SimplicialObject SSet.{v}) :
    loc.obj ((F).obj (realization.obj ((Q).obj ((Q).obj unitDiagram.{v} ⊗ (Q).obj X)))) ≅
      loc.obj ((F).obj (realization.obj (unitDiagram.{v} ⊗ (Q).obj X))) :=
  Localization.isoOfHom loc CGWH.weakHomotopyEquivalences ((F).map (leftUnitBridge d X))
    (geometricLeftUnitBridge_weak hfib d tc sk cof_cof cof_triv hcof X)

variable {D : Type uD} [Category.{vD} D] (dl : SimplicialObject SSet.{v} ⥤ D)
  [dl.IsLocalization diagramWeak]

local notation "sFac" => geometricSourceFac hfib d tc sk cof_cof cof_triv hcof loc dl
local notation "tFac" => geometricTargetFac hfib d tc sk cof_cof cof_triv hcof loc dl
local notation "desc" => descendedGeometricComparison hfib d tc sk cof_cof cof_triv hcof loc dl

/-- The exact descended comparison satisfies the left unit equation with its original factorization
charts. The actual unit map and CGWH product unitor are composed before localization. -/
theorem descendedGeometricComparison_left_unit (X : SimplicialObject SSet.{v}) :
    let A := (F).obj (realization.obj ((Q).obj X))
    (localizedGeometricLeftUnitBridge hfib d tc sk cof_cof cof_triv hcof loc X).inv ≫
      (sFac).inv.app (unitDiagram.{v}, X) ≫
      (desc).hom.app (dl.obj unitDiagram.{v}, dl.obj X) ≫
      (tFac).hom.app (unitDiagram.{v}, X) ≫
      loc.map (Limits.prod.map (chosenGeometricUnitMap d) (𝟙 A)) ≫
      loc.map (cgwhPointLeftUnitor A).hom =
    loc.map ((F).map (realization.map (leftUnitMap ((Q).obj X)))) := by
  let e := localizedGeometricLeftUnitBridge hfib d tc sk cof_cof cof_triv hcof loc X
  dsimp only
  rw [descendedGeometricComparison_hom_app]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
  rw [localizedGeometricComparison_hom_forward]
  calc
    _ = e.inv ≫ loc.map (geometricForward d unitDiagram.{v} X ≫
        (Limits.prod.map (chosenGeometricUnitMap d) (𝟙 ((F).obj (realization.obj ((Q).obj X))))) ≫
        (cgwhPointLeftUnitor ((F).obj (realization.obj ((Q).obj X)))).hom) := by
      rw [loc.map_comp, loc.map_comp]
    _ = e.inv ≫ loc.map ((F).map (leftUnitBridge d X ≫
        realization.map (leftUnitMap ((Q).obj X)))) :=
      congrArg (fun k => e.inv ≫ loc.map k) (geometricForward_leftUnit.{u, v} d X)
    _ = e.inv ≫ e.hom ≫ loc.map ((F).map (realization.map (leftUnitMap ((Q).obj X)))) := by
      rw [(F).map_comp, loc.map_comp]
      rfl
    _ = _ := Iso.inv_hom_id_assoc _ _

end SSet.DerivedNativeRealizationTensor
