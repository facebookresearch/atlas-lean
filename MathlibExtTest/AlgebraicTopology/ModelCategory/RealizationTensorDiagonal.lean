/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.ModelCategory.RealizationTensorDiagonal
public import MathlibExt.AlgebraicTopology.ModelCategory.RealizationTensorRight
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# The binary comparison for simplicial sets

Use actual cartesian diagonals and two varying diagrams of simplicial sets. The scalar
representation is the identity representation of the native tensor, not a comparison premise.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory Limits Opposite MonoidalCategory
open HomotopicalAlgebra.RealizationTensorDiagonal

namespace RealizationTensorDiagonalTest

local notation "W₀" => (𝟭 SSet)
local notation "T₀" => (W₀ ⋙ tensoringLeft SSet)
local notation "Real" => TensorCoend.functor (Functor.flip T₀) SSet.stdSimplex
local notation "Gen" => TensorCoend.diagram (Functor.flip T₀) SSet.stdSimplex

/-- The native comparison exists for arbitrary simplicial diagrams of simplicial sets. -/
def productComparison (X Y : SimplicialObject SSet) :
    (Real).obj (X ⊗ Y) ⟶ (Real).obj X ⊗ (Real).obj Y :=
  comparison (Iso.refl T₀) (cartesianWeightDiagonal W₀) X Y

example (X Y : SimplicialObject SSet) (j : SimplexCategory) :
    coend.ι ((Gen).obj (X ⊗ Y)) j ≫ productComparison X Y =
      (CartesianMonoidalCategory.lift (𝟙 (SSet.stdSimplex.obj j)) (𝟙 _) ▷
          (X.obj (op j) ⊗ Y.obj (op j))) ≫
        tensorμ (SSet.stdSimplex.obj j) (SSet.stdSimplex.obj j) (X.obj (op j)) (Y.obj (op j)) ≫
          (coend.ι ((Gen).obj X) j ⊗ₘ coend.ι ((Gen).obj Y) j) := by
  rw [productComparison, comparison_ι, split]
  simp only [Iso.refl_inv, Iso.refl_hom, NatTrans.id_app, Category.id_comp, Category.assoc]
  rfl

example {X X' Y Y' : SimplicialObject SSet} (a : X ⟶ X') (b : Y ⟶ Y') :
    (Real).map (a ⊗ₘ b) ≫ productComparison X' Y' =
      productComparison X Y ≫ ((Real).map a ⊗ₘ (Real).map b) :=
  comparison_naturality (Iso.refl T₀) (cartesianWeightDiagonal W₀) a b

end RealizationTensorDiagonalTest
