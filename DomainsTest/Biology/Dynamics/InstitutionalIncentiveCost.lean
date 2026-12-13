/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.InstitutionalIncentiveCost
import Mathlib.Tactic.NormNum

/-!
# Tests for the Fermi chain of institutional incentives

The donation-game payoff difference at `N = 3`, `b = 4`, `c = 1`; the public goods payoff
difference when the group is the whole population; a neutral (`β = 0`) Fermi step; a zero entry
of the transient matrix away from its three diagonals; and the auxiliary value of the cost for
`N < 2`.
-/

namespace DomainsTest.Biology.Dynamics.InstitutionalIncentiveCost

open Domains.Biology.Dynamics.InstitutionalIncentiveCost

example : donationPayoffDifference 3 4 1 = -3 := by
  norm_num [donationPayoffDifference]

example (r c : ℝ) : publicGoodsPayoffDifference 5 5 r c = -c := by
  simp [publicGoodsPayoffDifference]

example (δ θ : ℝ) : fermiStep 4 0 δ θ ⟨1, by decide⟩ true = 1 / 8 := by
  norm_num [fermiStep]

example (β δ θ : ℝ) : transientMatrix 5 β δ θ ⟨0, by decide⟩ ⟨3, by decide⟩ = 0 := by
  simp [transientMatrix]

example (reward : Bool) (β δ θ : ℝ) : expectedCost reward 1 β δ θ = 0 := by
  simp [expectedCost]

end DomainsTest.Biology.Dynamics.InstitutionalIncentiveCost
