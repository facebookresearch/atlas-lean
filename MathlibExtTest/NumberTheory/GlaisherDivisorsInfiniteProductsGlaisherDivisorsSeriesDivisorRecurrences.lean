/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GlaisherDivisorsInfiniteProductsGlaisherDivisorsSeriesDivisorRecurrences
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for Glaisher's series-divisor recurrences

The eight identities are specialized at positive indices. The square and triangular
identities also cover indices with no representation, where the convolution cancels.

Source: Hartosh Singh Bal and Gaurav Bhatnagar, *Glaisher's Divisors and Infinite
Products*, Journal of Integer Sequences 27 (2024), Article 24.1.6, Theorem 9.
-/

namespace MathlibExtTest.NumberTheory

namespace GlaisherDivisorsInfiniteProductsGlaisherDivisorsSeriesDivisorRecurrences

open MetaMathlibExt

local notation "pp" n:max => (Fintype.card (Nat.Partition n) : ℤ)
local notation "po" n:max => (Finset.card (Nat.Partition.odds n) : ℤ)
local notation "pd" n:max => (Finset.card (Nat.Partition.distincts n) : ℤ)
set_option quotPrecheck false in
local notation "pe" n:max =>
  ((Finset.univ.filter (fun π : Nat.Partition n ↦ ∀ i ∈ π.parts, Even i)).card : ℤ)
local notation "pb" n:max => (Nat.card (Nat.Overpartition n) : ℤ)
set_option quotPrecheck false in
local notation "rs" n:max => (Set.ncard {k : ℤ | k ^ 2 = (n : ℤ)} : ℤ)
set_option quotPrecheck false in
local notation "tr" n:max => (Set.ncard {k : ℕ | k * (k + 1) / 2 = n} : ℤ)

example : 4 * pp 4 = pp 3 + 3 * pp 2 + 4 * pp 1 + 7 * pp 0 := by
  have h := (glaisher_divisors_series_divisor_recurrences 4).1
  convert h using 1
  norm_num [Finset.sum_Icc_succ_top, ArithmeticFunction.sigma_one_apply, Nat.divisors,
    Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ, Finset.sum_filter]

example : 4 * po 4 = po 3 + po 2 + 4 * po 1 + po 0 := by
  have h := (glaisher_divisors_series_divisor_recurrences 4).2.1
  convert h using 1
  norm_num [Finset.sum_Icc_succ_top, Nat.divisors, Finset.sum_Ico_eq_sum_range,
    Finset.sum_range_succ, Finset.sum_filter, Nat.odd_iff]

example : 3 * po 3 = po 2 + po 1 + 4 * po 0 := by
  have h := (glaisher_divisors_series_divisor_recurrences 3).2.1
  convert h using 1
  norm_num [Finset.sum_Icc_succ_top, Nat.divisors, Finset.sum_Ico_eq_sum_range,
    Finset.sum_range_succ, Finset.sum_filter, Nat.odd_iff]

example : (∑ d ∈ Nat.divisors 6 with Even d, (d : ℤ)) = 8 := by
  have h := (glaisher_divisors_series_divisor_recurrences 6).2.2.1
  convert h using 1
  norm_num [Nat.divisors, Finset.sum_Ico_eq_sum_range,
    Finset.sum_range_succ, Finset.sum_filter, Nat.even_iff]

example : 4 * pe 4 = 2 * pe 2 + 6 * pe 0 := by
  have h := (glaisher_divisors_series_divisor_recurrences 4).2.2.2.1
  convert h using 1
  norm_num [Finset.sum_Icc_succ_top, Nat.divisors, Finset.sum_Ico_eq_sum_range,
    Finset.sum_range_succ, Finset.sum_filter, Nat.even_iff]

example : 4 * pb 4 = 2 * pb 3 + 4 * pb 2 + 8 * pb 1 + 8 * pb 0 := by
  have h := (glaisher_divisors_series_divisor_recurrences 4).2.2.2.2.1
  convert h using 1
  norm_num [Finset.sum_Icc_succ_top, Nat.divisors, Finset.sum_Ico_eq_sum_range,
    Finset.sum_range_succ, Finset.sum_filter, Nat.odd_iff]

example : 4 * rs 4 = 2 * rs 3 - 4 * rs 2 + 8 * rs 1 - 8 * rs 0 := by
  have h := (glaisher_divisors_series_divisor_recurrences 4).2.2.2.2.2.1
  convert h using 1
  norm_num [Finset.sum_Icc_succ_top, Nat.divisors, Finset.sum_Ico_eq_sum_range,
    Finset.sum_range_succ, Finset.sum_filter, Nat.odd_iff]
  ring

example : 3 * rs 3 = 2 * rs 2 - 4 * rs 1 + 8 * rs 0 := by
  have h := (glaisher_divisors_series_divisor_recurrences 3).2.2.2.2.2.1
  convert h using 1
  norm_num [Finset.sum_Icc_succ_top, Nat.divisors, Finset.sum_Ico_eq_sum_range,
    Finset.sum_range_succ, Finset.sum_filter, Nat.odd_iff]
  ring

example : 3 * tr 3 = tr 2 - tr 1 + 4 * tr 0 := by
  have h := (glaisher_divisors_series_divisor_recurrences 3).2.2.2.2.2.2.1
  convert h using 1
  norm_num [Finset.sum_Icc_succ_top, Nat.divisors, Finset.sum_Ico_eq_sum_range,
    Finset.sum_range_succ, Finset.sum_filter]
  ring

example : 2 * tr 2 = tr 1 - tr 0 := by
  have h := (glaisher_divisors_series_divisor_recurrences 2).2.2.2.2.2.2.1
  convert h using 1
  norm_num [Finset.sum_Icc_succ_top, Nat.divisors, Finset.sum_Ico_eq_sum_range,
    Finset.sum_range_succ, Finset.sum_filter]
  ring

example : 4 * pd 4 = pd 3 + pd 2 + 4 * pd 1 + pd 0 := by
  have h := (glaisher_divisors_series_divisor_recurrences 4).2.2.2.2.2.2.2
  convert h using 1
  norm_num [Finset.sum_Icc_succ_top, Nat.divisors, Finset.sum_Ico_eq_sum_range,
    Finset.sum_range_succ, Finset.sum_filter]

end GlaisherDivisorsInfiniteProductsGlaisherDivisorsSeriesDivisorRecurrences

end MathlibExtTest.NumberTheory
