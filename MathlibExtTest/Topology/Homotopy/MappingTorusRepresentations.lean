/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Homotopy.MappingTorusRepresentations
import Mathlib.Tactic

noncomputable section
open MappingTorusPresentation FundamentalGroup Set Function
open scoped unitInterval
variable {X G : Type*} [TopologicalSpace X] [PathConnectedSpace X] [Group G]

-- Every choice of stable letter is possible when the fiber representation is trivial.
example (f : C(X, X)) (b : X) (hb : f b = b) (t : G) :
    ∃! E : FundamentalGroup _ (fiber f b) →* G,
      E.comp (map (fiber f) b) = 1 ∧ E (stable f b hb) = t := by
  apply (representations ..).mpr; intro g; simp

end
