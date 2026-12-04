/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.ModelCategory.CotensorRealizationAdjunction

/-!
# The standard-simplex coend adjunction on generators

Consume both transposition directions and their naturality without supplying a realization
adjunction. The target maps are the original cotensor maps, not transports along a new iso.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

universe w u v

open CategoryTheory Limits Opposite HomotopicalAlgebra.CotensorResolution

namespace CotensorRealizationAdjunctionTest

variable {C : Type u} [Category.{v} C]
  {T : SSet.{w} ⥤ C ⥤ C} {U : SSet.{w}ᵒᵖ ⥤ C ⥤ C} (tc : T ⊣₂ U)
  [∀ G : SimplexCategoryᵒᵖ ⥤ SimplexCategory ⥤ C, HasCoend G]

local notation "Real" => TensorCoend.functor T.flip SSet.stdSimplex
local notation "gen" => TensorCoend.diagram T.flip SSet.stdSimplex

/-- The inverse transpose restricts to the inverse of the specified scalar mate. -/
theorem inverseOnGenerator (X : SimplicialObject C) (Y : C)
    (g : X ⟶ (right U).obj Y) (j : SimplexCategory) :
    coend.ι ((gen).obj X) j ≫ ((realizationAdjunction tc).homEquiv X Y).symm g =
      tc.homEquiv.symm (g.app (op j)) :=
  realizationAdjunction_homEquiv_symm_ι tc X Y g j

example {X X' : SimplicialObject C} (a : X' ⟶ X) (Y : C) (f : ((Real).obj X) ⟶ Y)
    (j : SimplexCategory) :
    ((realizationAdjunction tc).homEquiv X' Y ((Real).map a ≫ f)).app (op j) =
      a.app (op j) ≫ tc.homEquiv (coend.ι ((gen).obj X) j ≫ f) := by
  rw [Adjunction.homEquiv_naturality_left, NatTrans.comp_app,
    realizationAdjunction_homEquiv_app]
  rfl

example (X : SimplicialObject C) {Y Y' : C} (b : Y ⟶ Y') (f : ((Real).obj X) ⟶ Y)
    (j : SimplexCategory) :
    ((realizationAdjunction tc).homEquiv X Y' (f ≫ b)).app (op j) =
      tc.homEquiv (coend.ι ((gen).obj X) j ≫ f) ≫ (U.obj (op (SSet.stdSimplex.obj j))).map b := by
  rw [Adjunction.homEquiv_naturality_right, NatTrans.comp_app,
    realizationAdjunction_homEquiv_app]
  rfl

end CotensorRealizationAdjunctionTest
