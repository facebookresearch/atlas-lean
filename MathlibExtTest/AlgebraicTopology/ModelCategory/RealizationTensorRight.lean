/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.ModelCategory.RealizationTensorRight
public import MathlibExt.AlgebraicTopology.ModelCategory.CotensorRealizationBrown

/-!
# The native fixed-factor realization comparison

Test the comparison for the represented action itself, without supplying any interchange.
Also consume it with the original Reedy latching hypotheses on the same coend functor.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

universe u v w wκ

open CategoryTheory Limits Opposite MonoidalCategory
open HomotopicalAlgebra RealizationTensorRight
open scoped SSet.modelCategoryQuillen

namespace RealizationTensorRightTest

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [MonoidalClosed C]
  [∀ F : SimplexCategoryᵒᵖ ⥤ SimplexCategory ⥤ C, HasCoend F]

section StrictlyRepresented

variable (W : SSet.{w} ⥤ C)

local notation "T₀" => (W ⋙ tensoringLeft C)
local notation "Gen" => TensorCoend.diagram (Functor.flip T₀) SSet.stdSimplex

/-- For the represented action itself the two comparison maps use the associator and its inverse. -/
theorem represented_generators (A : C) (X : SimplicialObject C) (j : SimplexCategory) :
    (coend.ι ((Gen).obj X) j ▷ A ≫ (iso (Iso.refl T₀) A X).hom =
      (α_ (W.obj (SSet.stdSimplex.obj j)) (X.obj (op j)) A).hom ≫
        coend.ι ((Gen).obj (X ⋙ tensorRight A)) j) ∧
    (coend.ι ((Gen).obj (X ⋙ tensorRight A)) j ≫ (iso (Iso.refl T₀) A X).inv =
      (α_ (W.obj (SSet.stdSimplex.obj j)) (X.obj (op j)) A).inv ≫
        coend.ι ((Gen).obj X) j ▷ A) := by
  constructor
  · rw [hom_ι, interchange_hom]
    simp
    rfl
  · rw [inv_ι, interchange_inv]
    simp
    rfl

example (X : SimplicialObject C) {A A' : C} (g : A ⟶ A') :
    (TensorCoend.functor (Functor.flip T₀) SSet.stdSimplex).obj X ◁ g ≫
      (iso (Iso.refl T₀) A' X).hom =
    (iso (Iso.refl T₀) A X).hom ≫ (TensorCoend.functor (Functor.flip T₀) SSet.stdSimplex).map
      (Functor.whiskerLeft X ((tensoringRight C).map g)) :=
  right_naturality (Iso.refl T₀) X g

end StrictlyRepresented

section Reedy

variable [ModelCategory C]
  {T : SSet.{w} ⥤ C ⥤ C} {W : SSet.{w} ⥤ C} (e : W ⋙ tensoringLeft C ≅ T)
  {U : SSet.{w}ᵒᵖ ⥤ C ⥤ C} (tc : T ⊣₂ U)
  {L : C → C ⥤ SSet.{w}ᵒᵖ} (scalar : ∀ X, L X ⊣ U.flip.obj X)
  (cof_cof : ∀ ⦃K K' : SSet.{w}⦄ (k : K ⟶ K') ⦃A B : C⦄ (i : A ⟶ B),
    cofibrations SSet.{w} k → cofibrations C i →
      cofibrations C (Functor.PushoutObjObj.ofHasPushout T k i).ι)
  (cof_triv : ∀ ⦃K K' : SSet.{w}⦄ (k : K ⟶ K') ⦃A B : C⦄ (i : A ⟶ B),
    cofibrations SSet.{w} k → trivialCofibrations C i →
      trivialCofibrations C (Functor.PushoutObjObj.ofHasPushout T k i).ι)
  {κ : Cardinal.{wκ}} [Fact κ.IsRegular] [OrderBot κ.ord.ToType] (d : CofibrantGenerationData C κ)

local notation "R" => SimplicialObject.reedyStructure
local notation "Real" => TensorCoend.functor T.flip SSet.stdSimplex

include d tc scalar cof_cof cof_triv in
/-- The natural square uses the same actual realization map as the Brown theorem. -/
theorem weakRealizationMap_with_tensor_square {X Y : SimplicialObject C} (f : X ⟶ Y)
    (hw : ∀ j, weakEquivalences C (f.app j)) (A : C) :
    letI := ReedyModel.generatedModelCategory R d
    (∀ j, cofibrations C (ReedyStructure.latchingCorner R (initial.to X) j)) →
    (∀ j, cofibrations C (ReedyStructure.latchingCorner R (initial.to Y) j)) →
    WeakEquivalence ((Real).map f) ∧
      ((Real).map f ▷ A ≫ (iso e A Y).hom =
        (iso e A X).hom ≫ (Real).map (Functor.whiskerRight f (tensorRight A))) := by
  intro hX hY
  exact ⟨CotensorResolution.realization_map_weak_of_latchingCorners d tc scalar cof_cof cof_triv
    f hw hX hY, hom_naturality e A f⟩

end Reedy

end RealizationTensorRightTest
