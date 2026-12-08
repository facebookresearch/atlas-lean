/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.GFPCatalanIdentitiesSectionBinomialSumGeneratingFunction
import Mathlib.Tactic.NormNum

namespace MathlibExtTest.NumberTheory.Recurrences.GFPCatalanIdentitiesSectionBinomialSumGeneratingFunction

open Finset MetaMathlibExt

-- For ℓ = 2 and s = 0 the numerator is 1 - X, for any weight t.
example (t : ℤ) :
    PowerSeries.mk (fun n => ∑ i ∈ range (n + 1), (n.choose (2 * i + 0) : ℤ) * t ^ i) *
        ((1 - PowerSeries.X) ^ 2 - PowerSeries.C t * PowerSeries.X ^ 2) =
      1 - PowerSeries.X := by
  rw [sectionBinomialSum_generatingFunction t (s := 0) (ℓ := 2) (by decide)]
  norm_num [Finset.sum_range_succ, Nat.choose, sub_eq_add_neg]

-- For ℓ = 3 and s = 1 the numerator is X - X^2, for any weight t.
example (t : ℤ) :
    PowerSeries.mk (fun n => ∑ i ∈ range (n + 1), (n.choose (3 * i + 1) : ℤ) * t ^ i) *
        ((1 - PowerSeries.X) ^ 3 - PowerSeries.C t * PowerSeries.X ^ 3) =
      PowerSeries.X - PowerSeries.X ^ 2 := by
  rw [sectionBinomialSum_generatingFunction t (s := 1) (ℓ := 3) (by decide)]
  norm_num [Finset.sum_range_succ, Nat.choose, sub_eq_add_neg]

end MathlibExtTest.NumberTheory.Recurrences.GFPCatalanIdentitiesSectionBinomialSumGeneratingFunction
