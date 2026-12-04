/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.ModelCategory.DerivedTensorSourceProjection
import MathlibExt.AlgebraicTopology.ModelCategory.DerivedTensorSourceHom
import MathlibExt.AlgebraicTopology.TopologicalSpace.ModelCategory.PointedCGWHReplacements
import MathlibExt.Topology.Category.PointedCGWH.CurrentCanonicalSmashSM7

/-!
# The derived smash product and monoidal projection of pointed CGWH spaces

The original derived tensor producer and its lax monoidal projection are instantiated at the
actual `PointedCGWH = Under CGWH.point` with its native smash product, unit `S⁰`, the
transferred smash SM7 instance, and the actual cofibrant replacement
`PointedCGWH.cofibrantReplacement` (the original CGWH small-object factorization read on pointed
arrows). The projection to the pointed homotopy category is lax monoidal for the derived smash
product, normal on the unit and strong on cofibrant factors. The derived based mapping object is
evaluated on the same actual replacements.
-/

open CategoryTheory CategoryTheory.Limits MorphismProperty HomotopicalAlgebra Opposite
open MonoidalCategory
open scoped MonoidalCategory MonoidalClosed CGWH.modelCategory

universe u v

noncomputable section

namespace PointedCGWHMonoidalProjectionClient

open DerivedTensorSource DerivedTensorSource.MonoidalHo

local notation "Ho" => MorphismProperty.Localization (weakEquivalences PointedCGWH)
local notation "π" => MorphismProperty.Q (weakEquivalences PointedCGWH)

/-- The derived smash product on the pointed homotopy category, from the actual replacement. -/
@[instance_reducible]
def derivedSmash : MonoidalCategory (Ho) :=
  monoidalCategory PointedCGWH.cofibrantReplacement.{u, v}

/-- The projection to the pointed homotopy category is lax monoidal for the derived smash. -/
@[instance_reducible]
def projectionLax : letI := derivedSmash.{u, v}; (π).LaxMonoidal :=
  projectionLaxMonoidal PointedCGWH.cofibrantReplacement.{u, v}

/-- The derived smash of two projected pointed spaces is the projected smash of the actual
cofibrant replacements. -/
example (X Y : PointedCGWH.{u, v}) :
    ((tensor PointedCGWH.cofibrantReplacement.{u, v}).obj ((π).obj X)).obj ((π).obj Y) ≅
      (π).obj (PointedCGWH.cofibrantReplacement.Q.obj X ⊗
        PointedCGWH.cofibrantReplacement.Q.obj Y) :=
  comparison PointedCGWH.cofibrantReplacement X Y

/-- On cofibrant pointed spaces the derived smash is the ordinary smash. -/
example (X Y : PointedCGWH.{u, v}) [IsCofibrant X] [IsCofibrant Y] :
    ((tensor PointedCGWH.cofibrantReplacement.{u, v}).obj ((π).obj X)).obj ((π).obj Y) ≅
      (π).obj (X ⊗ Y) :=
  cofibrantComparison PointedCGWH.cofibrantReplacement X Y

/-- The lax tensorator is the comparison followed by the two actual replacement maps. -/
example (X Y : PointedCGWH.{u, v}) :
    letI := derivedSmash.{u, v}
    letI := projectionLax.{u, v}
    Functor.LaxMonoidal.μ (π) X Y =
      (comparison PointedCGWH.cofibrantReplacement X Y).hom ≫
        (π).map (PointedCGWH.cofibrantReplacement.q.app X ⊗ₘ
          PointedCGWH.cofibrantReplacement.q.app Y) :=
  projection_tensor_eq _ X Y

/-- The projection is strong at cofibrant pointed factors. -/
example (X Y : PointedCGWH.{u, v}) [IsCofibrant X] [IsCofibrant Y] :
    letI := derivedSmash.{u, v}
    letI := projectionLax.{u, v}
    IsIso (Functor.LaxMonoidal.μ (π) X Y) :=
  projection_tensor_isIso _ X Y

/-- The projection is normal: its unit comparison is the identity of the projected `S⁰`. -/
example :
    letI := derivedSmash.{u, v}
    letI := projectionLax.{u, v}
    Functor.LaxMonoidal.ε (π) = 𝟙 ((π).obj (𝟙_ PointedCGWH.{u, v})) :=
  projection_unit_eq _

/-- In particular `S⁰ ∧ S⁰` is computed by the actual smash. -/
example :
    letI := derivedSmash.{u, v}
    letI := projectionLax.{u, v}
    IsIso (Functor.LaxMonoidal.μ (π) (𝟙_ PointedCGWH.{u, v}) (𝟙_ PointedCGWH.{u, v})) :=
  let _ : IsCofibrant (𝟙_ PointedCGWH.{u, v}) := PointedCGWH.modelCategory.smashUnit_isCofibrant
  projection_tensor_isIso _ _ _

/-- The smash of two cofibrant pointed spaces is cofibrant. -/
example (X Y : PointedCGWH.{u, v}) [IsCofibrant X] [IsCofibrant Y] : IsCofibrant (X ⊗ Y) :=
  TensorCriteria.tensor_cofibrant X Y inferInstance inferInstance

/-- The derived based mapping object on the same actual replacements, at a cofibrant source, is
the ordinary based mapping object. -/
example (X Y : PointedCGWH.{u, v}) [IsCofibrant X] :
    ((derivedInternalHom PointedCGWH.cofibrantReplacement.{u, v}
        PointedCGWH.fibrantReplacement.{u, v}).obj (op ((π).obj X))).obj ((π).obj Y) ≅
      (π).obj ((ihom X).obj Y) :=
  let _ : IsFibrant Y := PointedCGWH.modelCategory.allObjectsFibrant Y
  cofibrantFibrantHomComparison _ _ X Y

/-- The actual pointed replacement keeps the original CGWH small-object first factor. -/
example (f : Arrow PointedCGWH.{u, v}) :
    ((PointedCGWH.cofibrantFactorizationData.{u, v}).i.app f).right =
      CGWH.cofibrantGenerationData.{u, v}.cofibrantFactorizationData.i.app
        ((Under.underlyingArrow CGWH.point.{u, v}).obj f) :=
  rfl

end PointedCGWHMonoidalProjectionClient

end
