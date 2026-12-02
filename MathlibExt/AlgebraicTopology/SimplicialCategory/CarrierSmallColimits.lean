/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.CarrierColimits

/-!
# Small colimits of simplicial categories

The category `Carrier.{u}` has colimits indexed by categories whose objects and morphisms lie in
`Type u`. Construct them by taking the colimit of object sets, pushing the stage enrichments to that
label set, and taking a fixed-label enriched colimit.
-/

noncomputable section
universe u
open CategoryTheory Limits

namespace CategoryTheory.SimplicialEnrichment.CarrierColimit

/--
The category `Carrier.{u}` has all colimits whose indexing object and morphism types lie in `Type
u`.
-/
instance hasSmallColimits : HasColimitsOfSize.{u, u} Carrier.{u} where
  has_colimits_of_shape _J _ := inferInstance

end CategoryTheory.SimplicialEnrichment.CarrierColimit
