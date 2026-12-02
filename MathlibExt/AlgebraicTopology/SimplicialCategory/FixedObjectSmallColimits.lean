/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.FixedObjectColimits

/-!
# Small colimits with fixed object labels

For `O : Type u`, the category of simplicial categories labelled by `O` has all colimits indexed by
categories whose objects and morphisms lie in `Type u`. These colimits are given by presentations of
the stage Hom generators and diagram relations.
-/

noncomputable section
universe u
open CategoryTheory Limits

namespace CategoryTheory.SimplicialEnrichment.FixedObjects

variable {O : Type u}

/--
For `O : Type u`, `FixedObjects O` has all colimits whose indexing object and morphism types lie in
`Type u`.
-/
instance hasSmallColimits : HasColimitsOfSize.{u, u} (FixedObjects O) where
  has_colimits_of_shape _ _ := inferInstance

end CategoryTheory.SimplicialEnrichment.FixedObjects
