/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.TensorCoend
public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
public import Mathlib.CategoryTheory.Monoidal.FunctorCategory

/-!
# Binary diagonal comparison for represented realization

A natural diagonal on the representing weights gives a map from realization of the
pointwise tensor of two simplicial diagrams to the tensor of their realizations. On every
standard-simplex generator it uses that weight diagonal and the middle-factor braiding,
then the two original coend injections. No comparison morphism is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u v w

open CategoryTheory Limits Opposite MonoidalCategory

namespace HomotopicalAlgebra.RealizationTensorDiagonal

section Cartesian

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

/-- For cartesian coefficients the representing weights have their actual product diagonals. -/
def cartesianWeightDiagonal (W : SSet.{w} ⥤ C) : W ⟶ W ⊗ W where
  app K := CartesianMonoidalCategory.lift (𝟙 (W.obj K)) (𝟙 (W.obj K))
  naturality K K' k := by
    change W.map k ≫ CartesianMonoidalCategory.lift (𝟙 _) (𝟙 _) =
      CartesianMonoidalCategory.lift (𝟙 _) (𝟙 _) ≫ (W.map k ⊗ₘ W.map k)
    simp only [CartesianMonoidalCategory.comp_lift, CartesianMonoidalCategory.lift_map,
      Category.comp_id, Category.id_comp]

end Cartesian

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {T : SSet.{w} ⥤ C ⥤ C} {W : SSet.{w} ⥤ C} (e : W ⋙ tensoringLeft C ≅ T)
  (δ : W ⟶ W ⊗ W)

/-- Split the actual scalar tensor using the weight diagonal and the middle-factor braiding. -/
def split (K : SSet.{w}) (A B : C) :
    (T.obj K).obj (A ⊗ B) ⟶ (T.obj K).obj A ⊗ (T.obj K).obj B :=
  (e.inv.app K).app (A ⊗ B) ≫ (δ.app K ▷ (A ⊗ B)) ≫
    MonoidalCategory.tensorμ (W.obj K) (W.obj K) A B ≫
      ((e.hom.app K).app A ⊗ₘ (e.hom.app K).app B)

/-- Weight change commutes with the represented split, using the same weight map in both factors. -/
@[reassoc]
theorem split_weight_naturality {K K' : SSet.{w}} (k : K ⟶ K') (A B : C) :
    (T.map k).app (A ⊗ B) ≫ split e δ K' A B =
      split e δ K A B ≫ ((T.map k).app A ⊗ₘ (T.map k).app B) := by
  have hi : (T.map k).app (A ⊗ B) ≫ (e.inv.app K').app (A ⊗ B) =
      (e.inv.app K).app (A ⊗ B) ≫ W.map k ▷ (A ⊗ B) :=
    congrArg (fun η => η.app (A ⊗ B)) (e.inv.naturality k)
  have hh (X : C) : W.map k ▷ X ≫ (e.hom.app K').app X =
      (e.hom.app K).app X ≫ (T.map k).app X :=
    congrArg (fun η => η.app X) (e.hom.naturality k)
  have hd : W.map k ≫ δ.app K' = δ.app K ≫ (W.map k ⊗ₘ W.map k) := δ.naturality k
  simp only [split, Category.assoc]
  rw [reassoc_of% hi, ← comp_whiskerRight_assoc, hd, comp_whiskerRight_assoc,
    MonoidalCategory.tensorμ_natural_left_assoc]
  simp only [tensorHom_comp_tensorHom, hh]

/-- Both coefficient maps pass through the same original braiding and representations. -/
@[reassoc]
theorem split_coefficient_naturality (K : SSet.{w}) {A A' B B' : C}
    (a : A ⟶ A') (b : B ⟶ B') :
    (T.obj K).map (a ⊗ₘ b) ≫ split e δ K A' B' =
      split e δ K A B ≫ ((T.obj K).map a ⊗ₘ (T.obj K).map b) := by
  have hi : (T.obj K).map (a ⊗ₘ b) ≫ (e.inv.app K).app (A' ⊗ B') =
      (e.inv.app K).app (A ⊗ B) ≫ W.obj K ◁ (a ⊗ₘ b) :=
    (e.inv.app K).naturality (a ⊗ₘ b)
  have hh {P Q : C} (f : P ⟶ Q) : W.obj K ◁ f ≫ (e.hom.app K).app Q =
      (e.hom.app K).app P ≫ (T.obj K).map f := (e.hom.app K).naturality f
  simp only [split, Category.assoc]
  rw [reassoc_of% hi, whisker_exchange_assoc (δ.app K) (a ⊗ₘ b)]
  change (e.inv.app K).app (A ⊗ B) ≫ δ.app K ▷ (A ⊗ B) ≫
    (W.obj K ⊗ W.obj K) ◁ (a ⊗ₘ b) ≫ _ = _
  rw [MonoidalCategory.tensorμ_natural_right_assoc]
  simp only [tensorHom_comp_tensorHom, hh]

variable [∀ F : SimplexCategoryᵒᵖ ⥤ SimplexCategory ⥤ C, HasCoend F]

local notation "Real" => TensorCoend.functor T.flip SSet.stdSimplex
local notation "Gen" => TensorCoend.diagram T.flip SSet.stdSimplex

/-- The diagonal comparison on the actual standard-simplex coends of two varying diagrams. -/
def comparison (X Y : SimplicialObject C) :
    (Real).obj (X ⊗ Y) ⟶ (Real).obj X ⊗ (Real).obj Y :=
  coend.desc (F := (Gen).obj (X ⊗ Y))
    (fun j => split e δ (SSet.stdSimplex.obj j) (X.obj (op j)) (Y.obj (op j)) ≫
      (coend.ι ((Gen).obj X) j ⊗ₘ coend.ι ((Gen).obj Y) j)) (by
    intro i j k
    let K := SSet.stdSimplex.obj i
    let K' := SSet.stdSimplex.obj j
    let f := SSet.stdSimplex.map k
    let a := X.map k.op
    let b := Y.map k.op
    change (T.obj K).map (a ⊗ₘ b) ≫ split e δ K (X.obj (op i)) (Y.obj (op i)) ≫
        (coend.ι ((Gen).obj X) i ⊗ₘ coend.ι ((Gen).obj Y) i) =
      (T.map f).app (X.obj (op j) ⊗ Y.obj (op j)) ≫
        split e δ K' (X.obj (op j)) (Y.obj (op j)) ≫
          (coend.ι ((Gen).obj X) j ⊗ₘ coend.ι ((Gen).obj Y) j)
    have hx : (T.obj K).map a ≫ coend.ι ((Gen).obj X) i =
        (T.map f).app (X.obj (op j)) ≫ coend.ι ((Gen).obj X) j :=
      coend.condition ((Gen).obj X) k
    have hy : (T.obj K).map b ≫ coend.ι ((Gen).obj Y) i =
        (T.map f).app (Y.obj (op j)) ≫ coend.ι ((Gen).obj Y) j :=
      coend.condition ((Gen).obj Y) k
    rw [split_coefficient_naturality_assoc, split_weight_naturality_assoc]
    simp only [tensorHom_comp_tensorHom, hx, hy]
    rfl)

/-- Each generator uses the same simplex in both coends, with the original braided split. -/
@[reassoc]
theorem comparison_ι (X Y : SimplicialObject C) (j : SimplexCategory) :
    coend.ι ((Gen).obj (X ⊗ Y)) j ≫ comparison e δ X Y =
      split e δ (SSet.stdSimplex.obj j) (X.obj (op j)) (Y.obj (op j)) ≫
        (coend.ι ((Gen).obj X) j ⊗ₘ coend.ι ((Gen).obj Y) j) := by
  unfold comparison
  rw [coend.ι_desc]

/-- The comparison commutes with arbitrary maps of both simplicial diagrams. -/
theorem comparison_naturality {X X' Y Y' : SimplicialObject C} (a : X ⟶ X') (b : Y ⟶ Y') :
    (Real).map (a ⊗ₘ b) ≫ comparison e δ X' Y' =
      comparison e δ X Y ≫ ((Real).map a ⊗ₘ (Real).map b) := by
  apply coend.hom_ext
  intro j
  rw [← Category.assoc, TensorCoend.map_ι, Category.assoc, comparison_ι, comparison_ι_assoc]
  change (T.obj (SSet.stdSimplex.obj j)).map (a.app (op j) ⊗ₘ b.app (op j)) ≫ _ = _
  rw [split_coefficient_naturality_assoc]
  simp only [tensorHom_comp_tensorHom, TensorCoend.map_ι]
  rfl

end HomotopicalAlgebra.RealizationTensorDiagonal
