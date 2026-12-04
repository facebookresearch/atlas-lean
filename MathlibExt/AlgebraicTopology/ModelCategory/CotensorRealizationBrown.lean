/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.ModelCategory.CotensorRealizationAdjunction
public import MathlibExt.AlgebraicTopology.ModelCategory.QuillenBrown

/-!
# Weak invariance of the standard-simplex coend realization

The constructed tensor-coend realization is left Quillen for the generated simplicial Reedy
model. Brown's lemma applies to the actual coend map of a degreewise weak equivalence whose
source and target are Reedy cofibrant. The cofibrancy hypotheses can be checked on the two
families of initial-source latching corners.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

universe u v w wκ

open CategoryTheory Limits MorphismProperty
open scoped SSet.modelCategoryQuillen

namespace HomotopicalAlgebra.CotensorResolution

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  {κ : Cardinal.{wκ}} [Fact κ.IsRegular] [OrderBot κ.ord.ToType] (d : CofibrantGenerationData C κ)

local notation "R" => SimplicialObject.reedyStructure

/-- Cofibrancy in the generated Reedy model is the initial-source latching-corner test. -/
theorem isReedyCofibrant_iff_latchingCorners (X : SimplicialObject C) :
    letI := ReedyModel.generatedModelCategory R d
    IsCofibrant X ↔ ∀ j, cofibrations C (ReedyStructure.latchingCorner R (initial.to X) j) := by
  let _ := ReedyModel.generatedModelCategory R d
  rw [isCofibrant_iff, cofibration_iff]
  rfl

variable {T : SSet.{w} ⥤ C ⥤ C} {U : SSet.{w}ᵒᵖ ⥤ C ⥤ C} (tc : T ⊣₂ U)
  {L : C → C ⥤ SSet.{w}ᵒᵖ} (scalar : ∀ X, L X ⊣ U.flip.obj X)
  (cof_cof : ∀ ⦃K K' : SSet.{w}⦄ (k : K ⟶ K') ⦃A B : C⦄ (i : A ⟶ B),
    cofibrations SSet.{w} k → cofibrations C i →
      cofibrations C (Functor.PushoutObjObj.ofHasPushout T k i).ι)
  (cof_triv : ∀ ⦃K K' : SSet.{w}⦄ (k : K ⟶ K') ⦃A B : C⦄ (i : A ⟶ B),
    cofibrations SSet.{w} k → trivialCofibrations C i →
      trivialCofibrations C (Functor.PushoutObjObj.ofHasPushout T k i).ι)
  [∀ F : SimplexCategoryᵒᵖ ⥤ SimplexCategory ⥤ C, HasCoend F]

local notation "Real" => TensorCoend.functor T.flip SSet.stdSimplex

include scalar cof_cof cof_triv in
/-- The actual tensor-coend adjunction to the simplex cotensor resolution is Quillen. -/
theorem realizationAdjunction_isQuillen :
    letI := ReedyModel.generatedModelCategory R d
    (realizationAdjunction tc).IsQuillenAdjunction :=
  realization_isQuillen tc scalar cof_cof cof_triv d (realizationAdjunction tc)

include tc scalar cof_cof cof_triv in
/-- The coend realization map of a pointwise weak equivalence between Reedy-cofibrant diagrams
is weak. Both endpoints must be cofibrant in the same generated Reedy model. -/
theorem realization_map_weak {X Y : SimplicialObject C} (f : X ⟶ Y)
    (hw : ∀ j, weakEquivalences C (f.app j)) :
    letI := ReedyModel.generatedModelCategory R d
    IsCofibrant X → IsCofibrant Y → WeakEquivalence ((Real).map f) := by
  let _ := ReedyModel.generatedModelCategory R d
  intro hX hY
  let _ : IsCofibrant X := hX
  let _ : IsCofibrant Y := hY
  let _ : (realizationAdjunction tc).IsQuillenAdjunction :=
    realizationAdjunction_isQuillen d tc scalar cof_cof cof_triv
  let _ : WeakEquivalence f := (weakEquivalence_iff f).mpr hw
  exact Adjunction.IsQuillenAdjunction.map_weakEquivalence_of_cofibrant
    (adj := realizationAdjunction tc) f

include d tc scalar cof_cof cof_triv in
/-- Use the two families of initial-source latching cofibrations directly in the Brown argument. -/
theorem realization_map_weak_of_latchingCorners {X Y : SimplicialObject C} (f : X ⟶ Y)
    (hw : ∀ j, weakEquivalences C (f.app j)) :
    letI := ReedyModel.generatedModelCategory R d
    (∀ j, cofibrations C (ReedyStructure.latchingCorner R (initial.to X) j)) →
    (∀ j, cofibrations C (ReedyStructure.latchingCorner R (initial.to Y) j)) →
      WeakEquivalence ((Real).map f) := by
  let _ := ReedyModel.generatedModelCategory R d
  intro hX hY
  exact realization_map_weak d tc scalar cof_cof cof_triv f hw
    ((isReedyCofibrant_iff_latchingCorners d X).mpr hX)
    ((isReedyCofibrant_iff_latchingCorners d Y).mpr hY)

end HomotopicalAlgebra.CotensorResolution
