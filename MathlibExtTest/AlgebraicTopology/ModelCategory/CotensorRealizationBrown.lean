/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.ModelCategory.CotensorRealizationBrown

/-!
# Weak equivalence of the actual realization map

Consume the two initial latching-corner tests and verify that the weak map has the original
formula on every coend injection.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

universe u v w wκ

open CategoryTheory Limits Opposite HomotopicalAlgebra CotensorResolution
open scoped SSet.modelCategoryQuillen

namespace CotensorRealizationBrownTest

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  {T : SSet.{w} ⥤ C ⥤ C} {U : SSet.{w}ᵒᵖ ⥤ C ⥤ C} (tc : T ⊣₂ U)
  {L : C → C ⥤ SSet.{w}ᵒᵖ} (scalar : ∀ X, L X ⊣ U.flip.obj X)
  (cof_cof : ∀ ⦃K K' : SSet.{w}⦄ (k : K ⟶ K') ⦃A B : C⦄ (i : A ⟶ B),
    cofibrations SSet.{w} k → cofibrations C i →
      cofibrations C (Functor.PushoutObjObj.ofHasPushout T k i).ι)
  (cof_triv : ∀ ⦃K K' : SSet.{w}⦄ (k : K ⟶ K') ⦃A B : C⦄ (i : A ⟶ B),
    cofibrations SSet.{w} k → trivialCofibrations C i →
      trivialCofibrations C (Functor.PushoutObjObj.ofHasPushout T k i).ι)
  {κ : Cardinal.{wκ}} [Fact κ.IsRegular] [OrderBot κ.ord.ToType] (d : CofibrantGenerationData C κ)
  [∀ F : SimplexCategoryᵒᵖ ⥤ SimplexCategory ⥤ C, HasCoend F]

local notation "R" => SimplicialObject.reedyStructure
local notation "Real" => TensorCoend.functor T.flip SSet.stdSimplex
local notation "Gen" => TensorCoend.diagram T.flip SSet.stdSimplex

include d tc scalar cof_cof cof_triv in
/-- The actual weak realization map retains the original coefficient map on each generator. -/
theorem weak_and_generator {X Y : SimplicialObject C} (f : X ⟶ Y)
    (hw : ∀ j, weakEquivalences C (f.app j)) :
    letI := ReedyModel.generatedModelCategory R d
    (∀ j, cofibrations C (ReedyStructure.latchingCorner R (initial.to X) j)) →
    (∀ j, cofibrations C (ReedyStructure.latchingCorner R (initial.to Y) j)) →
    WeakEquivalence ((Real).map f) ∧
      ∀ j : SimplexCategory, coend.ι ((Gen).obj X) j ≫ (Real).map f =
        (T.obj (SSet.stdSimplex.obj j)).map (f.app (op j)) ≫ coend.ι ((Gen).obj Y) j := by
  intro hX hY
  exact ⟨realization_map_weak_of_latchingCorners d tc scalar cof_cof cof_triv f hw hX hY,
    fun j => TensorCoend.map_ι T.flip SSet.stdSimplex f j⟩

example :
    letI := ReedyModel.generatedModelCategory R d
    (realizationAdjunction tc).IsQuillenAdjunction :=
  realizationAdjunction_isQuillen d tc scalar cof_cof cof_triv

end CotensorRealizationBrownTest
