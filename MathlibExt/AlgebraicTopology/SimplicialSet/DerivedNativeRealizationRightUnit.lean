/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SimplicialSet.NativeRealizationRightUnit
public import MathlibExt.AlgebraicTopology.SimplicialSet.DerivedNativeRealizationAssociativity

/-!
# The right unit on native chosen realization representatives

Keep the constant zero-simplex diagram and its chosen Reedy replacement. The comparison
from the extra replacement of the tensor uses two actual counits: the outer one on the tensor
and the inner one on the unit diagram. Realization sends their composite to a weak equivalence.
After inverting it, the original descended binary comparison satisfies the right unit equation
in its localization factorization charts. Tensoring and the unitors are taken before localization.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe w wκ uH vH uD vD

open CategoryTheory Limits MorphismProperty MonoidalCategory HomotopicalAlgebra
open SSet.RealizationDiagonalGenerators
  (realization scalar unitDiagram realizationUnitIso rightUnitMap comparison_natural)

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

/-- Realize the actual replacement counit of the constant zero-simplex diagram and then identify
its realization with the coefficient tensor unit. -/
def chosenUnitMap : realization.obj ((Q).obj unitDiagram.{w}) ⟶ 𝟙_ SSet.{w} :=
  realization.map ((q).app unitDiagram.{w}) ≫ realizationUnitIso.{w}.hom

/-- The same right bridge as in the triple comparison, specialized to the unit counit. Here the
outer replacement is on `QX ⊗ Q(const Δ[0])` and both actual counits are retained. -/
def rightUnitBridge (X : SimplicialObject SSet.{w}) :
    realization.obj ((Q).obj ((Q).obj X ⊗ (Q).obj unitDiagram.{w})) ⟶
      realization.obj ((Q).obj X ⊗ unitDiagram.{w}) :=
  realization.map ((q).app ((Q).obj X ⊗ (Q).obj unitDiagram.{w}) ≫
    ((Q).obj X ◁ (q).app unitDiagram.{w}))

/-- Before localization, the actual chosen comparison followed by the unit passes through both
counits and the original diagram unitor with constant `Δ[0]`. -/
theorem rightUnitRoute_eq (X : SimplicialObject SSet.{w}) :
    comparison d X unitDiagram.{w} ≫
      (realization.obj ((Q).obj X) ◁ chosenUnitMap d) ≫
        (ρ_ (realization.obj ((Q).obj X))).hom =
      rightUnitBridge d X ≫ realization.map (rightUnitMap ((Q).obj X)) := by
  let A := (Q).obj X
  let I := unitDiagram.{w}
  let p := realization.map ((q).app (A ⊗ (Q).obj I))
  have h := comparison_natural (𝟙 A) ((q).app I)
  rw [realization.map_id A, id_tensorHom, id_tensorHom] at h
  change realization.map (A ◁ (q).app I) ≫ c A I =
    c A ((Q).obj I) ≫ (realization.obj A ◁ realization.map ((q).app I)) at h
  have hunit := SSet.RealizationDiagonalGenerators.comparison_right_unit A
  change p ≫ c A ((Q).obj I) ≫
    (realization.obj A ◁ (realization.map ((q).app I) ≫ realizationUnitIso.{w}.hom)) ≫
    (ρ_ (realization.obj A)).hom = _
  rw [whiskerLeft_comp, rightUnitBridge, realization.map_comp]
  calc
    _ = p ≫ (c A ((Q).obj I) ≫ (realization.obj A ◁ realization.map ((q).app I))) ≫
          (realization.obj A ◁ realizationUnitIso.{w}.hom) ≫
            (ρ_ (realization.obj A)).hom := by simp only [Category.assoc]
    _ = p ≫ (realization.map (A ◁ (q).app I) ≫ c A I) ≫
          (realization.obj A ◁ realizationUnitIso.{w}.hom) ≫
            (ρ_ (realization.obj A)).hom :=
      congrArg (fun k => p ≫ k ≫ (realization.obj A ◁ realizationUnitIso.{w}.hom) ≫
        (ρ_ (realization.obj A)).hom) h.symm
    _ = p ≫ realization.map (A ◁ (q).app I) ≫ realization.map (rightUnitMap A) := by
      simpa only [Category.assoc] using
        congrArg (fun k => p ≫ realization.map (A ◁ (q).app I) ≫ k) hunit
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
/-- The unit counit is realized weakly; the remaining unit comparison is an actual isomorphism. -/
theorem chosenUnitMap_weak : WeakEquivalence (chosenUnitMap d) := by
  rw [chosenUnitMap]
  let _ := realization_counit_weak d tc sk cof_cof cof_triv hcof unitDiagram.{w}
  infer_instance

include tc sk cof_cof cof_triv hcof in
/-- The composite of the actual outer counit and the tensored unit counit is realized weakly. -/
theorem rightUnitBridge_weak (X : SimplicialObject SSet.{w}) :
    WeakEquivalence (rightUnitBridge d X) := by
  rw [rightUnitBridge, realization.map_comp]
  let _ := realization_counit_weak d tc sk cof_cof cof_triv hcof
    ((Q).obj X ⊗ (Q).obj unitDiagram.{w})
  have h := realization_tensor_map_weak d tc sk cof_cof cof_triv hcof
    (𝟙 ((Q).obj X)) ((q).app unitDiagram.{w}) (diagramWeak.id_mem ((Q).obj X))
    (counit_diagramWeak d unitDiagram.{w})
  rw [id_tensorHom] at h
  let _ := h
  infer_instance

variable {H : Type uH} [Category.{vH} H] (loc : SSet.{w} ⥤ H)
  [loc.IsLocalization (weakEquivalences SSet.{w})]

/-- The exact chosen unit map, inverted in the coefficient localization. -/
def chosenUnitIso : loc.obj (realization.obj ((Q).obj unitDiagram.{w})) ≅ loc.obj (𝟙_ SSet.{w}) :=
  Localization.isoOfHom loc (weakEquivalences SSet.{w}) (chosenUnitMap d)
    ((weakEquivalence_iff _).mp (chosenUnitMap_weak d tc sk cof_cof cof_triv hcof))

/-- The weak composite of the two actual counits, inverted in the coefficient localization. -/
def rightUnitBridgeIso (X : SimplicialObject SSet.{w}) :
    loc.obj (realization.obj ((Q).obj ((Q).obj X ⊗ (Q).obj unitDiagram.{w}))) ≅
      loc.obj (realization.obj ((Q).obj X ⊗ unitDiagram.{w})) :=
  Localization.isoOfHom loc (weakEquivalences SSet.{w}) (rightUnitBridge d X)
    ((weakEquivalence_iff _).mp (rightUnitBridge_weak d tc sk cof_cof cof_triv hcof X))

variable {D : Type uD} [Category.{vD} D] (dl : SimplicialObject SSet.{w} ⥤ D)
  [dl.IsLocalization diagramWeak]

/-- The actual descended binary comparison satisfies the right unit equation on chosen
representatives, read in both original factorization charts. The tensor with the unit map
and the right unitor in the coefficient category are applied before localizing. -/
theorem localized_right_unit (X : SimplicialObject SSet.{w}) :
    (rightUnitBridgeIso d tc sk cof_cof cof_triv hcof loc X).inv ≫
      onOriginal d tc sk cof_cof cof_triv hcof loc dl X unitDiagram.{w} ≫
      loc.map (realization.obj ((Q).obj X) ◁ chosenUnitMap d) ≫
      loc.map (ρ_ (realization.obj ((Q).obj X))).hom =
    loc.map (realization.map (rightUnitMap ((Q).obj X))) := by
  rw [onOriginal_eq]
  let e := rightUnitBridgeIso d tc sk cof_cof cof_triv hcof loc X
  calc
    _ = e.inv ≫ loc.map (comparison d X unitDiagram.{w} ≫
        (realization.obj ((Q).obj X) ◁ chosenUnitMap d) ≫
        (ρ_ (realization.obj ((Q).obj X))).hom) := by
      simp only [Functor.map_comp]
      rfl
    _ = e.inv ≫ loc.map (rightUnitBridge d X ≫ realization.map (rightUnitMap ((Q).obj X))) :=
      congrArg (fun k => e.inv ≫ loc.map k) (rightUnitRoute_eq d X)
    _ = e.inv ≫ e.hom ≫ loc.map (realization.map (rightUnitMap ((Q).obj X))) := by
      rw [loc.map_comp]
      rfl
    _ = _ := Iso.inv_hom_id_assoc _ _

end SSet.DerivedNativeRealizationTensor
