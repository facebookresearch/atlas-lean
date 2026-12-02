/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.FixedObjectLimits

/-!
# Hom evaluation preserves fixed-label limits

Let `O : Type u` and `J` be a small indexing category such that `SSet.{u}` has limits of shape `J`.
Limits of simplicial categories labelled by `O` are computed on each Hom simplicial set. Thus the
Hom-evaluation functor at any pair of labels preserves these limits.
-/

noncomputable section
universe u v
open CategoryTheory Limits

namespace CategoryTheory.SimplicialEnrichment.FixedObjects.HomLimit

variable {O : Type u} {J : Type v} [SmallCategory J] [HasLimitsOfShape J SSet.{u}]
  (F : J ⥤ FixedObjects O)

/--
For a small indexing category `J` such that `SSet.{u}` has limits of shape `J`, evaluating the
enriched limit cone of `F` at labels `x y : O` gives a limit cone for `homDiagram F x y`.
-/
def evaluatedIsLimit (x y : O) : IsLimit ((evaluation x y).mapCone (cone F)) := by
  apply IsLimit.ofIsoLimit (limit.isLimit (homDiagram F x y))
  refine Cone.ext (Iso.refl _) ?_
  intro j
  change 𝟙 _ ≫ homMap (projection F j) x y = limit.π (homDiagram F x y) j
  exact (Category.id_comp _).trans (homMap_projection F j x y)

/--
For a small indexing category `J` such that `SSet.{u}` has limits of shape `J`, Hom evaluation at
labels `x y : O` preserves the limit of `F : J ⥤ FixedObjects O`.
-/
instance evaluationPreservesLimit (x y : O) : PreservesLimit F (evaluation x y) :=
  preservesLimit_of_preserves_limit_cone (isLimit F) (evaluatedIsLimit F x y)

/--
For a small indexing category `J` such that `SSet.{u}` has limits of shape `J`, the Hom-evaluation
functor at labels `x y : O` preserves all limits of shape `J` in `FixedObjects O`.
-/
instance evaluationPreservesLimitsOfShape (x y : O) : PreservesLimitsOfShape J (evaluation x
  y) where
  preservesLimit {K} := evaluationPreservesLimit K x y

end CategoryTheory.SimplicialEnrichment.FixedObjects.HomLimit
