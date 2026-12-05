/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SimplicialSet.CGWHChosenRealizationBifunctor
public import MathlibExt.AlgebraicTopology.SimplicialSet.DerivedNativeRealizationRightUnit
public import MathlibExt.AlgebraicTopology.TopologicalSpace.CGWH.FiniteZero

/-!
# The right unit of the descended native geometric comparison

Use the original constant zero simplex and the native CGWH point. The point-set product
unitor is its first projection; the chosen right bridge realizes the actual outer and unit
replacement counits. After inverting that bridge, the original descended comparison
commutes with the two right unitors in the original factorization charts.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u v wκ uH vH uD vD

open CategoryTheory Limits MorphismProperty MonoidalCategory HomotopicalAlgebra
open SSet.RealizationDiagonalGenerators
  (realization scalar unitDiagram zeroSimplexUnitIso rightUnitMap geometricTensorIso
    geometricTensorIso_natural geometricTensorIso_hom_fst)
open scoped Simplicial

namespace SSet.DerivedNativeRealizationTensor

local notation "F" => SSet.toCGWH

/-- Identify realization of the ordinary simplicial tensor unit with the original CGWH point,
through the actual general-to-finite comparison of the zero simplex. -/
def geometricUnitToPoint : SSet.toCGWH.{u, v}.obj (𝟙_ SSet.{v}) ≅ CGWH.point.{u, v} :=
  (F).mapIso zeroSimplexUnitIso.{v}.symm ≪≫
    CGWH.finiteRealizationIso (Δ[0] : SSet.{v}) ≪≫
      SSet.toCGWHOfFinite_stdSimplex_zero_iso_point

/-- The right unitor for the original CGWH categorical product with its native point. -/
def cgwhPointRightUnitor (A : CGWH.{u, v}) : A ⨯ CGWH.point ≅ A where
  hom := Limits.prod.fst
  inv := Limits.prod.lift (𝟙 A) (CGWH.point_isTerminal.from A)
  hom_inv_id := by
    apply Limits.prod.hom_ext
    · simp
    · exact CGWH.point_isTerminal.hom_ext _ _
  inv_hom_id := by simp

/-- The original tensorator takes the right unitor with an actual map to the simplicial unit
into the CGWH product unitor with the same map, realized to the native point. -/
theorem geometricTensor_right_unit (A K : SSet.{v}) (f : K ⟶ 𝟙_ SSet.{v}) :
    (geometricTensorIso.{u, v} A K).hom ≫
      Limits.prod.map (𝟙 (SSet.toCGWH.{u, v}.obj A))
        ((F).map f ≫ geometricUnitToPoint.{u, v}.hom) ≫
      (cgwhPointRightUnitor ((F).obj A)).hom =
    (F).map ((A ◁ f) ≫ (ρ_ A).hom) := by
  have h := geometricTensorIso_natural.{u, v} (𝟙 A) f
  rw [(F).map_id, id_tensorHom] at h
  calc
    _ = (geometricTensorIso.{u, v} A K).hom ≫
        Limits.prod.map (𝟙 (SSet.toCGWH.{u, v}.obj A)) ((F).map f) ≫ Limits.prod.fst := by
      simp only [cgwhPointRightUnitor, Limits.prod.map_fst, Category.comp_id]
    _ = (F).map (A ◁ f) ≫ (geometricTensorIso.{u, v} A (𝟙_ SSet.{v})).hom ≫
        Limits.prod.fst := by
      simpa only [Category.assoc] using congrArg
        (fun k => k ≫ (Limits.prod.fst : (F).obj A ⨯ (F).obj (𝟙_ SSet.{v}) ⟶ _)) h.symm
    _ = _ := by
      rw [geometricTensorIso_hom_fst, ← CartesianMonoidalCategory.rightUnitor_hom, (F).map_comp]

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

/-- The chosen unit map to the actual CGWH point, using the original realized unit counit. -/
def chosenGeometricUnitMap :
    SSet.toCGWH.{u, v}.obj (realization.obj ((Q).obj unitDiagram.{v})) ⟶ CGWH.point.{u, v} :=
  (F).map (chosenUnitMap d) ≫ geometricUnitToPoint.{u, v}.hom

/-- The chosen point-set right unit route through the exact geometric tensorator. -/
theorem geometricForward_rightUnit (X : SimplicialObject SSet.{v}) :
    let A := SSet.toCGWH.{u, v}.obj (realization.obj ((Q).obj X))
    geometricForward d X unitDiagram.{v} ≫ Limits.prod.map (𝟙 A) (chosenGeometricUnitMap d) ≫
      (cgwhPointRightUnitor A).hom =
    (F).map (rightUnitBridge d X ≫ realization.map (rightUnitMap ((Q).obj X))) := by
  dsimp only
  rw [geometricForward, Category.assoc, chosenGeometricUnitMap]
  rw [geometricTensor_right_unit, ← (F).map_comp]
  exact congrArg (fun k => SSet.toCGWH.{u, v}.map k) (rightUnitRoute_eq d X)

include hfib tc sk cof_cof cof_triv hcof in
/-- The actual geometric choice of unit is weak in the native CGWH class. -/
theorem chosenGeometricUnitMap_weak :
    CGWH.weakHomotopyEquivalences.{u, v} (chosenGeometricUnitMap.{u, v} d) := by
  let W := CGWH.weakHomotopyEquivalences.{u, v}
  let _ : W.RespectsIso := inferInstanceAs
    ((TopCat.weakHomotopyEquivalences.inverseImage CGWH.cgwhToTop.{u, v}).RespectsIso)
  exact MorphismProperty.RespectsIso.postcomp W geometricUnitToPoint.{u, v}.hom _
    (toCGWH_map_weak_of_cofibrant hfib (chosenUnitMap d)
      ((weakEquivalence_iff _).mp (chosenUnitMap_weak d tc sk cof_cof cof_triv hcof))
      (coefficient_cofibrant hcof _) (coefficient_cofibrant hcof _))

include hfib tc sk cof_cof cof_triv hcof in
/-- Both actual right bridge counits are weak after geometric realization. -/
theorem geometricRightUnitBridge_weak (X : SimplicialObject SSet.{v}) :
    CGWH.weakHomotopyEquivalences.{u, v} (SSet.toCGWH.{u, v}.map (rightUnitBridge d X)) :=
  toCGWH_map_weak_of_cofibrant hfib _
    ((weakEquivalence_iff _).mp (rightUnitBridge_weak d tc sk cof_cof cof_triv hcof X))
    (coefficient_cofibrant hcof _) (coefficient_cofibrant hcof _)

variable {H : Type uH} [Category.{vH} H] (loc : CGWH.{u, v} ⥤ H)
  [loc.IsLocalization (CGWH.weakHomotopyEquivalences.{u, v})]

/-- The chosen unit isomorphism after inverting the actual geometric unit map. -/
def localizedGeometricUnitIso :
    loc.obj ((F).obj (realization.obj ((Q).obj unitDiagram.{v}))) ≅ loc.obj CGWH.point :=
  Localization.isoOfHom loc CGWH.weakHomotopyEquivalences (chosenGeometricUnitMap d)
    (chosenGeometricUnitMap_weak hfib d tc sk cof_cof cof_triv hcof)

/-- The localized bridge inverts exactly the realized outer and unit counits. -/
def localizedGeometricRightUnitBridge (X : SimplicialObject SSet.{v}) :
    loc.obj ((F).obj (realization.obj ((Q).obj ((Q).obj X ⊗ (Q).obj unitDiagram.{v})))) ≅
      loc.obj ((F).obj (realization.obj ((Q).obj X ⊗ unitDiagram.{v}))) :=
  Localization.isoOfHom loc CGWH.weakHomotopyEquivalences ((F).map (rightUnitBridge d X))
    (geometricRightUnitBridge_weak hfib d tc sk cof_cof cof_triv hcof X)

variable {D : Type uD} [Category.{vD} D] (dl : SimplicialObject SSet.{v} ⥤ D)
  [dl.IsLocalization diagramWeak]

local notation "sFac" => geometricSourceFac hfib d tc sk cof_cof cof_triv hcof loc dl
local notation "tFac" => geometricTargetFac hfib d tc sk cof_cof cof_triv hcof loc dl
local notation "desc" => descendedGeometricComparison hfib d tc sk cof_cof cof_triv hcof loc dl

/-- The right unit equation for the exact descended CGWH comparison on chosen representatives.
The original diagrams, both factorization maps, the two actual counits and the geometric
product unitor all occur. The tensoring in the target is taken before localizing. -/
theorem descendedGeometricComparison_right_unit (X : SimplicialObject SSet.{v}) :
    let A := (F).obj (realization.obj ((Q).obj X))
    (localizedGeometricRightUnitBridge hfib d tc sk cof_cof cof_triv hcof loc X).inv ≫
      (sFac).inv.app (X, unitDiagram.{v}) ≫
      (desc).hom.app (dl.obj X, dl.obj unitDiagram.{v}) ≫
      (tFac).hom.app (X, unitDiagram.{v}) ≫
      loc.map (Limits.prod.map (𝟙 A) (chosenGeometricUnitMap d)) ≫
      loc.map (cgwhPointRightUnitor A).hom =
    loc.map ((F).map (realization.map (rightUnitMap ((Q).obj X)))) := by
  let e := localizedGeometricRightUnitBridge hfib d tc sk cof_cof cof_triv hcof loc X
  dsimp only
  rw [descendedGeometricComparison_hom_app]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
  rw [localizedGeometricComparison_hom_forward]
  calc
    _ = e.inv ≫ loc.map (geometricForward d X unitDiagram.{v} ≫
        (Limits.prod.map (𝟙 ((F).obj (realization.obj ((Q).obj X)))) (chosenGeometricUnitMap d)) ≫
        (cgwhPointRightUnitor ((F).obj (realization.obj ((Q).obj X)))).hom) := by
      rw [loc.map_comp, loc.map_comp]
    _ = e.inv ≫ loc.map ((F).map (rightUnitBridge d X ≫
        realization.map (rightUnitMap ((Q).obj X)))) :=
      congrArg (fun k => e.inv ≫ loc.map k) (geometricForward_rightUnit.{u, v} d X)
    _ = e.inv ≫ e.hom ≫ loc.map ((F).map (realization.map (rightUnitMap ((Q).obj X)))) := by
      rw [(F).map_comp, loc.map_comp]
      rfl
    _ = _ := Iso.inv_hom_id_assoc _ _

end SSet.DerivedNativeRealizationTensor
