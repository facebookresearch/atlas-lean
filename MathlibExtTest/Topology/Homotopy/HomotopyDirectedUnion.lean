/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Homotopy.HomotopyDirectedUnion
import Mathlib.Tactic

noncomputable section
open Set HomotopyUnion Topology CategoryTheory Limits

-- In degree one the group isomorphism carries a stage loop to its ordinary fundamental-
-- group image, with the multiplication convention of Mathlib's path fundamental group.
example {X J : Type} [TopologicalSpace X] [Preorder J] [IsDirectedOrder J] [Nonempty J]
    (S : J →o Set X) (x : X) (hx : ∀ i, x ∈ S i)
    (h : ∀ K : Set X, IsCompact K → ∃ i, K ⊆ S i) (i : J) (a : π_ 1 (S i) ⟨x, hx i⟩) :
    let D := basedStages S x hx ⋙ PointedTopCat.homotopyGroupFunctor 0
    HomotopyGroup.pi1MulEquivFundamentalGroup
        ((groups S x hx h 0).hom ((GrpCat.FilteredColimits.colimitCocone D).ι.app i a)) =
      FundamentalGroup.mapOfEq (ContinuousMap.subtypeVal (S i)) rfl
        (HomotopyGroup.pi1MulEquivFundamentalGroup a) := by
  dsimp only
  rw [groups_leg]; exact HomotopyGroup.pi1MulEquivFundamentalGroup_mapOfEq _ _ _

end
