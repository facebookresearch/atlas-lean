/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algorithms.GaussSeidelAuction
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

open AssignmentDual

example {n : ℕ} (i : Fin n) : (initialGaussSeidelAuctionState n).IsUnassigned i := by
  simp [GaussSeidelAuctionState.IsUnassigned, initialGaussSeidelAuctionState]

private def oneCost : Fin 1 → Fin 1 → ℤ := fun _ _ ↦ 3

example : isGaussSeidelAuctionBid oneCost (initialGaussSeidelAuctionState 1) 0 0 3 3 := by
  decide

private def twoCost : Fin 2 → Fin 2 → ℤ := ![![1, 4], ![2, 3]]

-- Object zero is best for person zero, and object one supplies the second-best value `w = 4`.
example : isGaussSeidelAuctionBid twoCost (initialGaussSeidelAuctionState 2) 0 0 1 4 := by
  decide

private def previouslyOwned : GaussSeidelAuctionState 2 where
  owner := ![some 1, none]
  price := ![0, 0]
  owner_injective := by decide

private def afterBid : GaussSeidelAuctionState 2 where
  owner := ![some 0, none]
  price := ![4, 0]
  owner_injective := by decide

-- Person zero takes object zero from person one, and its price becomes `4 - 1 + 1 = 4`.
example : gaussSeidelAuctionStep twoCost 1 previouslyOwned afterBid := by
  refine ⟨0, 0, 1, 4, ?_⟩
  decide

private def completeOne : GaussSeidelAuctionState 1 where
  owner := ![some 0]
  price := ![1]
  owner_injective := by decide

private theorem initialStepOne :
    gaussSeidelAuctionStep oneCost 1 (initialGaussSeidelAuctionState 1) completeOne := by
  refine ⟨0, 0, 3, 3, ?_⟩
  decide

-- A concrete one-step execution is a complete run, so the relational algorithm is non-vacuous.
example : gaussSeidelAuction oneCost 1 completeOne := by
  refine ⟨by decide, Relation.ReflTransGen.single initialStepOne, ?_⟩
  decide
