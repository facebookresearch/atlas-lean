/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.TensorCoendAdjunction
public import MathlibExt.AlgebraicTopology.ModelCategory.CotensorResolutionQuillen

/-!
# The standard-simplex coend realization adjunction

The left adjoint to the simplex cotensor resolution is its tensor coend, with the given
standard-simplex weights. This constructs the adjunction used in the Reedy Quillen criterion.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

universe w u v

open CategoryTheory Limits Opposite

namespace HomotopicalAlgebra.CotensorResolution

variable {C : Type u} [Category.{v} C]
  {T : SSet.{w} ⥤ C ⥤ C} {U : SSet.{w}ᵒᵖ ⥤ C ⥤ C} (tc : T ⊣₂ U)
  [∀ F : SimplexCategoryᵒᵖ ⥤ SimplexCategory ⥤ C, HasCoend F]

/-- The weighted coend by the original standard simplices is left adjoint to the original
cotensor resolution. Only the scalar tensor–cotensor adjunction is supplied. -/
def realizationAdjunction : TensorCoend.functor T.flip SSet.stdSimplex ⊣ right U :=
  TensorCoend.adjunction SSet.stdSimplex tc

/-- The transpose at a simplex uses that simplex's original coend injection and scalar mate. -/
theorem realizationAdjunction_homEquiv_app (X : SimplicialObject C) (Y : C)
    (f : (TensorCoend.functor T.flip SSet.stdSimplex).obj X ⟶ Y) (j : SimplexCategory) :
    ((realizationAdjunction tc).homEquiv X Y f).app (op j) =
      tc.homEquiv (coend.ι ((TensorCoend.diagram T.flip SSet.stdSimplex).obj X) j ≫ f) := by
  change ((TensorCoend.adjunction SSet.stdSimplex tc).homEquiv X Y f).app (op j) = _
  rw [TensorCoend.adjunction_homEquiv]
  exact TensorCoend.homEquiv_app SSet.stdSimplex tc X Y f j

/-- The inverse transpose recovers the inverse scalar mate on each original coend injection. -/
@[reassoc]
theorem realizationAdjunction_homEquiv_symm_ι (X : SimplicialObject C) (Y : C)
    (g : X ⟶ (right U).obj Y) (j : SimplexCategory) :
    coend.ι ((TensorCoend.diagram T.flip SSet.stdSimplex).obj X) j ≫
      ((realizationAdjunction tc).homEquiv X Y).symm g = tc.homEquiv.symm (g.app (op j)) := by
  change coend.ι _ j ≫ ((TensorCoend.adjunction SSet.stdSimplex tc).homEquiv X Y).symm g = _
  rw [TensorCoend.adjunction_homEquiv]
  exact TensorCoend.homEquiv_symm_ι SSet.stdSimplex tc X Y g j

end HomotopicalAlgebra.CotensorResolution
