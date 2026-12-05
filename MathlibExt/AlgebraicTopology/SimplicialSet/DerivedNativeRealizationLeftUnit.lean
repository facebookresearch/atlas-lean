/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SimplicialSet.NativeRealizationLeftUnit
public import MathlibExt.AlgebraicTopology.SimplicialSet.DerivedNativeRealizationRightUnit

/-!
# The left unit on native chosen realization representatives

The bridge realizes the outer replacement counit of the tensor and the inner replacement
counit of the literal constant zero simplex, tensored on the left. The original descended
binary comparison, read in its localization factorization charts, then satisfies the left
unit equation with the native unitors. Tensoring is performed before localization.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe w wκ uH vH uD vD

open CategoryTheory Limits MorphismProperty MonoidalCategory HomotopicalAlgebra
open SSet.RealizationDiagonalGenerators
  (realization scalar unitDiagram realizationUnitIso leftUnitMap comparison_natural)

namespace SSet.DerivedNativeRealizationTensor

variable [ModelCategory SSet.{w}]
  {κ : Cardinal.{wκ}} [Fact κ.IsRegular] [OrderBot κ.ord.ToType]
  (d : CofibrantGenerationData SSet.{w} κ)

local notation "R" => SimplicialObject.reedyStructure
local notation "Q" =>
  @CofibrantReplacementData.Q _ _ (ReedyModel.generatedModelCategory R d) (replacement d)
local notation "q" =>
  @CofibrantReplacementData.q _ _ (ReedyModel.generatedModelCategory R d) (replacement d)
local notation "c" => SSet.RealizationDiagonalGenerators.comparison

/-- Realize both actual counits: the outer one on the tensor, then the inner one on the unit. -/
def leftUnitBridge (X : SimplicialObject SSet.{w}) :
    realization.obj ((Q).obj ((Q).obj unitDiagram.{w} ⊗ (Q).obj X)) ⟶
      realization.obj (unitDiagram.{w} ⊗ (Q).obj X) :=
  realization.map ((q).app ((Q).obj unitDiagram.{w} ⊗ (Q).obj X) ≫
    ((q).app unitDiagram.{w} ▷ (Q).obj X))

/-- Before localization, the chosen comparison followed by the left unit factors through both
counits and the native diagram unitor for the constant zero simplex. -/
theorem leftUnitRoute_eq (X : SimplicialObject SSet.{w}) :
    comparison d unitDiagram.{w} X ≫
      (chosenUnitMap d ▷ realization.obj ((Q).obj X)) ≫
        (λ_ (realization.obj ((Q).obj X))).hom =
      leftUnitBridge d X ≫ realization.map (leftUnitMap ((Q).obj X)) := by
  let A := (Q).obj X
  let I := unitDiagram.{w}
  let p := realization.map ((q).app ((Q).obj I ⊗ A))
  have h := comparison_natural ((q).app I) (𝟙 A)
  rw [realization.map_id A, tensorHom_id, tensorHom_id] at h
  change realization.map ((q).app I ▷ A) ≫ c I A =
    c ((Q).obj I) A ≫ (realization.map ((q).app I) ▷ realization.obj A) at h
  have hunit := SSet.RealizationDiagonalGenerators.comparison_left_unit A
  change p ≫ c ((Q).obj I) A ≫
    ((realization.map ((q).app I) ≫ realizationUnitIso.{w}.hom) ▷ realization.obj A) ≫
    (λ_ (realization.obj A)).hom = _
  rw [comp_whiskerRight, leftUnitBridge, realization.map_comp]
  calc
    _ = p ≫ (c ((Q).obj I) A ≫ (realization.map ((q).app I) ▷ realization.obj A)) ≫
          (realizationUnitIso.{w}.hom ▷ realization.obj A) ≫
            (λ_ (realization.obj A)).hom := by simp only [Category.assoc]
    _ = p ≫ (realization.map ((q).app I ▷ A) ≫ c I A) ≫
          (realizationUnitIso.{w}.hom ▷ realization.obj A) ≫
            (λ_ (realization.obj A)).hom :=
      congrArg (fun k => p ≫ k ≫ (realizationUnitIso.{w}.hom ▷ realization.obj A) ≫
        (λ_ (realization.obj A)).hom) h.symm
    _ = p ≫ realization.map ((q).app I ▷ A) ≫ realization.map (leftUnitMap A) := by
      simpa only [Category.assoc] using
        congrArg (fun k => p ≫ realization.map ((q).app I ▷ A) ≫ k) hunit
    _ = _ := (Category.assoc _ _ _).symm

variable {U : SSet.{w}ᵒᵖ ⥤ SSet.{w} ⥤ SSet.{w}} (tc : scalar.{w} ⊣₂ U)
  {L : SSet.{w} → SSet.{w} ⥤ SSet.{w}ᵒᵖ} (sk : ∀ X, L X ⊣ U.flip.obj X)
  (cof_cof : ∀ ⦃K K' : SSet.{w}⦄ (k : K ⟶ K') ⦃A B : SSet.{w}⦄ (i : A ⟶ B),
    Mono k → cofibrations SSet.{w} i →
      cofibrations SSet.{w} (Functor.PushoutObjObj.ofHasPushout scalar k i).ι)
  (cof_triv : ∀ ⦃K K' : SSet.{w}⦄ (k : K ⟶ K') ⦃A B : SSet.{w}⦄ (i : A ⟶ B),
    Mono k → trivialCofibrations SSet.{w} i →
      trivialCofibrations SSet.{w} (Functor.PushoutObjObj.ofHasPushout scalar k i).ι)
  (hcof : cofibrations SSet.{w} = monomorphisms SSet.{w})

include tc sk cof_cof cof_triv hcof in
/-- The realized outer and left-tensored inner counits are weak. -/
theorem leftUnitBridge_weak (X : SimplicialObject SSet.{w}) :
    WeakEquivalence (leftUnitBridge d X) := by
  rw [leftUnitBridge, realization.map_comp]
  let _ := realization_counit_weak d tc sk cof_cof cof_triv hcof
    ((Q).obj unitDiagram.{w} ⊗ (Q).obj X)
  have h := realization_tensor_map_weak d tc sk cof_cof cof_triv hcof
    ((q).app unitDiagram.{w}) (𝟙 ((Q).obj X)) (counit_diagramWeak d unitDiagram.{w})
    (diagramWeak.id_mem ((Q).obj X))
  rw [tensorHom_id] at h
  let _ := h
  infer_instance

variable {H : Type uH} [Category.{vH} H] (loc : SSet.{w} ⥤ H)
  [loc.IsLocalization (weakEquivalences SSet.{w})]

/-- Invert the realized composite of the two specified counits. -/
def leftUnitBridgeIso (X : SimplicialObject SSet.{w}) :
    loc.obj (realization.obj ((Q).obj ((Q).obj unitDiagram.{w} ⊗ (Q).obj X))) ≅
      loc.obj (realization.obj (unitDiagram.{w} ⊗ (Q).obj X)) :=
  Localization.isoOfHom loc (weakEquivalences SSet.{w}) (leftUnitBridge d X)
    ((weakEquivalence_iff _).mp (leftUnitBridge_weak d tc sk cof_cof cof_triv hcof X))

variable {D : Type uD} [Category.{vD} D] (dl : SimplicialObject SSet.{w} ⥤ D)
  [dl.IsLocalization diagramWeak]

/-- The exact descended binary comparison satisfies the left unit equation in its two original
factorization charts. The unit and tensor maps are applied before localizing. -/
theorem localized_left_unit (X : SimplicialObject SSet.{w}) :
    (leftUnitBridgeIso d tc sk cof_cof cof_triv hcof loc X).inv ≫
      onOriginal d tc sk cof_cof cof_triv hcof loc dl unitDiagram.{w} X ≫
      loc.map (chosenUnitMap d ▷ realization.obj ((Q).obj X)) ≫
      loc.map (λ_ (realization.obj ((Q).obj X))).hom =
    loc.map (realization.map (leftUnitMap ((Q).obj X))) := by
  rw [onOriginal_eq]
  let e := leftUnitBridgeIso d tc sk cof_cof cof_triv hcof loc X
  calc
    _ = e.inv ≫ loc.map (comparison d unitDiagram.{w} X ≫
        (chosenUnitMap d ▷ realization.obj ((Q).obj X)) ≫
        (λ_ (realization.obj ((Q).obj X))).hom) := by
      simp only [Functor.map_comp]
      rfl
    _ = e.inv ≫ loc.map (leftUnitBridge d X ≫ realization.map (leftUnitMap ((Q).obj X))) :=
      congrArg (fun k => e.inv ≫ loc.map k) (leftUnitRoute_eq d X)
    _ = e.inv ≫ e.hom ≫ loc.map (realization.map (leftUnitMap ((Q).obj X))) := by
      rw [loc.map_comp]
      rfl
    _ = _ := Iso.inv_hom_id_assoc _ _

end SSet.DerivedNativeRealizationTensor
