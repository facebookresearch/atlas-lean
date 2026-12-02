/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.CarrierLimitUniversal

/-!
# Small limits and object forgetting

For a small indexing category `J`, limits of an enriched diagram exist when its object diagram has a
limit in `Type u` and `SSet.{u}` has limits of shape `J`. Object forgetting preserves these limits.
Consequently `Carrier.{u}` has all universe-`u` small limits, including finite limits.
-/

noncomputable section
universe u v
open CategoryTheory Limits

namespace CategoryTheory.SimplicialEnrichment.CarrierLimit
open FixedObjects

variable {J : Type v} [SmallCategory J] (F : J ⥤ Carrier.{u})
variable [HasLimit (F ⋙ forgetObjects)] [HasLimitsOfShape J SSet.{u}]

/--
Assume that `F ⋙ forgetObjects` has a limit in `Type u` and that `SSet.{u}` has limits of shape `J`.
Forgetting the enrichment of `cone F` gives a limit cone for `F ⋙ forgetObjects`.
-/
def objectConeIsLimit : IsLimit (forgetObjects.mapCone (cone F)) := by
  apply IsLimit.ofIsoLimit (limit.isLimit (F ⋙ forgetObjects))
  refine Cone.ext (verticesEquiv (fixedObject F)).toIso ?_
  intro j
  apply ConcreteCategory.hom_ext
  intro x
  exact projection_obj F j x

/--
Assume that `F ⋙ forgetObjects` has a limit in `Type u` and that `SSet.{u}` has limits of shape `J`.
The object-forgetting functor preserves the limit of `F`.
-/
instance forgetObjectsPreservesLimit : PreservesLimit F forgetObjects :=
  preservesLimit_of_preserves_limit_cone (isLimit F) (objectConeIsLimit F)

/--
For a small indexing category `J`, if `Type u` and `SSet.{u}` have limits of shape `J`, then
`Carrier.{u}` has limits of shape `J`.
-/
instance hasLimitsOfShape [HasLimitsOfShape J (Type u)] : HasLimitsOfShape J Carrier.{u} where
  has_limit F := ⟨⟨cone F, isLimit F⟩⟩

/--
For a small indexing category `J`, if `Type u` and `SSet.{u}` have limits of shape `J`, object
forgetting preserves limits of that shape.
-/
instance forgetObjectsPreservesLimitsOfShape [HasLimitsOfShape J (Type u)] :
    PreservesLimitsOfShape J forgetObjects.{u} where
  preservesLimit {F} := forgetObjectsPreservesLimit F

/--
The category `Carrier.{u}` has all limits whose indexing object and morphism types lie in `Type u`.
-/
instance hasSmallLimits : HasLimitsOfSize.{u, u} Carrier.{u} where
  has_limits_of_shape _J _ := inferInstance

/--
Object forgetting preserves limits whose indexing object and morphism types lie in `Type u`.
-/
instance forgetObjectsPreservesSmallLimits : PreservesLimitsOfSize.{u, u} forgetObjects.{u} where
  preservesLimitsOfShape := inferInstance

end CategoryTheory.SimplicialEnrichment.CarrierLimit
