/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.TopOrderStatistics

@[expose] public section

/-! # Compatibility names for the highest and second-highest bids

The laws of the largest and second-largest of finitely many independent values live in
`MathlibExt.Probability.Distributions.TopOrderStatistics`, namespace
`MathlibExt.Probability.OrderStatistics`. This module makes the same declarations available,
without restating them, under the names that the single-item pricing modules use
(`MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.highestBid` and so on), so that importers
of this module are unaffected by the move.
-/

namespace MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

export MathlibExt.Probability.OrderStatistics (
  highestBid secondHighestBid highestBid_nonneg secondHighestBid_nonneg lt_highestBid_iff
  le_highestBid_iff lt_secondHighestBid_iff secondHighestBid_le_highestBid
  continuous_highestBid continuous_secondHighestBid measurable_highestBid
  measurable_secondHighestBid setOf_highestBid_lt setOf_secondHighestBid_le pi_highestBid_lt
  pi_secondHighestBid_le pi_le_highestBid pi_lt_secondHighestBid_eq mul_one_sub_log_le
  le_prod_add_sum_of_le_prod one_div_one_add_le_exp prod_one_div_le_exp exp_le_prod_one_div
  secondCDF_eq pi_lt_secondHighestBid_ge pi_le_highestBid_ge)

end MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
