/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SimplicialSet.NativeRealizationRightUnit

/-!
# The left unit of native standard-simplex realization

Use the same constant zero-simplex diagram and the same realized unit isomorphism as on the
right. The left unit equation is proved directly on the identity-weight coend generators.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe w

open CategoryTheory Limits Opposite MonoidalCategory
open scoped Simplicial

namespace SSet.RealizationDiagonalGenerators

/-- The original left unitor with the literal constant zero simplex as unit representative. -/
def leftUnitMap (X : SimplicialObject SSet.{w}) : unitDiagram.{w} ⊗ X ⟶ X :=
  ((SimplicialObject.const _).map zeroSimplexUnitIso.{w}.hom ▷ X) ≫ (λ_ X).hom

/-- The diagram left unit map retains the second coefficient on an original pair of simplices. -/
theorem leftUnitMap_apply (X : SimplicialObject SSet.{w}) (m i : SimplexCategoryᵒᵖ)
    (y : (Δ[0] : SSet.{w}).obj m) (x : (X.obj i).obj m) :
    ((leftUnitMap X).app i).app m ⟨y, x⟩ = x := rfl

/-- The actual binary comparison commutes with the original left unitors. -/
theorem comparison_left_unit (X : SimplicialObject SSet.{w}) :
    comparison unitDiagram.{w} X ≫ (realizationUnitIso.{w}.hom ▷ realization.obj X) ≫
      (λ_ (realization.obj X)).hom = realization.map (leftUnitMap X) := by
  apply (cancel_epi (diagonalIso (unitDiagram.{w} ⊗ X)).inv).mp
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  rintro ⟨y, x⟩
  change (λ_ (realization.obj X)).hom.app m
      ((realizationUnitIso.{w}.hom ▷ realization.obj X).app m
        ((comparison unitDiagram.{w} X).app m
          (generator (unitDiagram.{w} ⊗ X) (𝟙 m.unop) ⟨y, x⟩))) =
    (realization.map (leftUnitMap X)).app m
      (generator (unitDiagram.{w} ⊗ X) (𝟙 m.unop) ⟨y, x⟩)
  rw [comparison_identity_generator, realization_map_identity_generator]
  rfl

end SSet.RealizationDiagonalGenerators
