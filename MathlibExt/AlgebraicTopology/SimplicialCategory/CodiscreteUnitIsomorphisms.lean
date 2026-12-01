/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.FixedObjectCodiscreteTerminal
import MathlibExt.AlgebraicTopology.SimplicialCategory.SimplicialUnitScalarFunctorNaturality

/-!
# Isomorphisms in the codiscrete underlying category

For the codiscrete simplicial enrichment on any object type `O`, every pair of objects is isomorphic
in its underlying ordinary category. The forward and inverse morphisms evaluate to the unique
simplex of the tensor-unit Hom object in every degree.
-/

noncomputable section
universe u
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

namespace CategoryTheory.SimplicialEnrichment.FixedObjects.CodiscreteTerminal
variable (O : Type u)

/-- For an object type `O` and objects `a,b` of its codiscrete enrichment, the isomorphism between
`a,b` in the underlying ordinary category defined by the unique unit-valued morphisms. -/
def unitIso (a b : (object O).val) :
    ForgetEnrichment.of SSet.{u} a ≅ ForgetEnrichment.of SSet.{u} b where
  hom := ForgetEnrichment.homOf SSet.{u} (𝟙 (𝟙_ SSet.{u}))
  inv := ForgetEnrichment.homOf SSet.{u} (𝟙 (𝟙_ SSet.{u}))
  hom_inv_id := by
    change (_ : 𝟙_ SSet.{u} ⟶ 𝟙_ SSet.{u}) = _
    exact (isTerminalTensorUnit : IsTerminal (𝟙_ SSet.{u})).hom_ext _ _
  inv_hom_id := by
    change (_ : 𝟙_ SSet.{u} ⟶ 𝟙_ SSet.{u}) = _
    exact (isTerminalTensorUnit : IsTerminal (𝟙_ SSet.{u})).hom_ext _ _

/-- For objects `a,b` of the codiscrete enrichment on `O` and degree `q`, the forward underlying
isomorphism evaluates under `unitScalarFunctor` to the unique simplex `PUnit.unit`. -/
theorem unitIso_hom_scalar (a b : (object O).val) (q : SimplexCategoryᵒᵖ) :
    (SSet.unitScalarFunctor (object O).val q).map (unitIso O a b).hom = PUnit.unit := rfl

/-- For objects `a,b` of the codiscrete enrichment on `O` and degree `q`, the inverse underlying
isomorphism evaluates under `unitScalarFunctor` to the unique simplex `PUnit.unit`. -/
theorem unitIso_inv_scalar (a b : (object O).val) (q : SimplexCategoryᵒᵖ) :
    (SSet.unitScalarFunctor (object O).val q).map (unitIso O a b).inv = PUnit.unit := rfl

end CategoryTheory.SimplicialEnrichment.FixedObjects.CodiscreteTerminal
