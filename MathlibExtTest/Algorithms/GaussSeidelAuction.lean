/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algorithms.GaussSeidelAuction

open AssignmentDual

example {n : ℕ} (i : Fin n) : (initialGaussSeidelAuctionState n).IsUnassigned i := by
  simp [GaussSeidelAuctionState.IsUnassigned, initialGaussSeidelAuctionState]

private def oneCost : Fin 1 → Fin 1 → ℤ := fun _ _ ↦ 3

example : isGaussSeidelAuctionBid oneCost (initialGaussSeidelAuctionState 1) 0 0 3 3 := by
  simp [isGaussSeidelAuctionBid, oneCost, initialGaussSeidelAuctionState]

example {n : ℕ} (c : Fin n → Fin n → ℤ) (final : GaussSeidelAuctionState n) :
    scaledGaussSeidelAuction c final =
      gaussSeidelAuction (fun i j ↦ ((n + 1 : ℕ) : ℤ) * c i j) 1 final :=
  rfl
