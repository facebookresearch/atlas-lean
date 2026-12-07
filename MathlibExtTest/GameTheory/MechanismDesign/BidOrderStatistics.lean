/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.BidOrderStatistics

/-! # The compatibility names are the probability declarations

The single-item pricing names resolve to the declarations in
`MathlibExt.Probability.OrderStatistics`, not to copies.
-/

open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

example : @highestBid = @MathlibExt.Probability.OrderStatistics.highestBid := rfl
example : @secondHighestBid = @MathlibExt.Probability.OrderStatistics.secondHighestBid := rfl

-- Both namespaces open: the names are not ambiguous, since they denote the same declarations.
open MathlibExt.Probability.OrderStatistics in
example (b : Fin 3 → ℝ) : secondHighestBid b ≤ highestBid b := secondHighestBid_le_highestBid b
