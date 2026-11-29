/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.FixedObjectLimits

/-!
# Hom evaluation preserves the enriched limits

The constructed enriched limit has the literal scalar limit Hom and
the same projection maps. The evaluation cone is therefore
genuinely limiting. This includes the terminal object and every
small scalar limit supported by the simplicial-set universe.
-/

noncomputable section
universe u v
open CategoryTheory Limits

namespace CategoryTheory.SimplicialEnrichment.FixedObjects.HomLimit

variable {O : Type u} {J : Type v} [SmallCategory J] [HasLimitsOfShape J SSet.{u}]
  (F : J ⥤ FixedObjects O)

/-- For `J : Type v` with `[SmallCategory J]` and `[HasLimitsOfShape J SSet.{u}]`, Hom evaluation
at `x` and `y` gives an `IsLimit` witness for the evaluated enriched limit cone over
`homDiagram F x y`. -/
def evaluatedIsLimit (x y : O) : IsLimit ((evaluation x y).mapCone (cone F)) := by
  apply IsLimit.ofIsoLimit (limit.isLimit (homDiagram F x y))
  refine Cone.ext (Iso.refl _) ?_
  intro j
  change 𝟙 _ ≫ homMap (projection F j) x y = limit.π (homDiagram F x y) j
  exact (Category.id_comp _).trans (homMap_projection F j x y)

/-- For `J : Type v` with `[SmallCategory J]` and `[HasLimitsOfShape J SSet.{u}]`, Hom evaluation
at `x` and `y` preserves the limit of `F`. -/
instance evaluationPreservesLimit (x y : O) : PreservesLimit F (evaluation x y) :=
  preservesLimit_of_preserves_limit_cone (isLimit F) (evaluatedIsLimit F x y)

/-- For `J : Type v` with `[SmallCategory J]` and `[HasLimitsOfShape J SSet.{u}]`, each
fixed-label Hom evaluation preserves limits of shape `J`. -/
instance evaluationPreservesLimitsOfShape (x y : O) : PreservesLimitsOfShape J (evaluation x
  y) where
  preservesLimit {K} := evaluationPreservesLimit K x y

end CategoryTheory.SimplicialEnrichment.FixedObjects.HomLimit
