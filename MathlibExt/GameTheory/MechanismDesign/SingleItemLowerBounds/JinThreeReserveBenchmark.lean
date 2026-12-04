/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.SingleItemLowerBounds.JinFourReserveBenchmark
public import MathlibExt.GameTheory.MechanismDesign.SingleItemLowerBounds.JinThreeReserve

@[expose] public section

/-! # The best anonymous reserve revenue in Jin et al.'s three-buyer instance

The three buyers of Jin, Lu, Tang and Xiao's instance (`jinThreeLaws`) are an equal-revenue buyer
`TRI(∞)`, a triangular buyer with top value `v₁ = 1.5699` and a buyer with the fixed value `v₂`,
the root of the reserve equation. Both finite tops earn exactly `1`
(`jinThree_reserveRevenue_v₁`, `jinThree_reserveRevenue_v₂`), so by the location theorem for
such buyers:

* `jinThree_anonymousReserveBenchmark_eq`: the anonymous reserve benchmark is exactly `1`;
* `jinThree_anonymousReserveRevenue_v₁`, `jinThree_anonymousReserveRevenue_v₂`: it is attained at
  both finite tops;
* `jinThree_anonymousReserveRevenue_of_gt_top`, `jinThree_anonymousReserveRevenue_lt_one`: above
  `v₁` the second-highest value never exceeds the reserve (`jinThree_secondTail_eq_zero`), but the
  equal-revenue buyer still buys alone and the reserve `r` earns `r / (r + 1)`, strictly less
  than `1`.

This is the statement `AR = 1` in the proof of Theorem 3 of Jin et al., with the tail above all
tops, where the paper writes `AR(v₀) = AR(∞) = 1`, a limit that no reserve attains.

Source: Y. Jin, P. Lu, Z. G. Tang and T. Xiao, "Tight revenue gaps among simple mechanisms",
*SIAM Journal on Computing*, doi:10.1137/19M126178X; §5, proof of Theorem 3, and Lemma 9 of the
author version arXiv:1804.00480v2 (2020).
-/

open MeasureTheory Set
open scoped ENNReal

namespace MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

/-- The three buyers have the shape `threeBuyerLaws`. -/
theorem jinThreeLaws_eq_threeBuyerLaws :
    jinThreeLaws = threeBuyerLaws triangularInfLaw jinThreeθ₁ jinThreeV₂ :=
  rfl

theorem jinThreeV₂_nonneg : 0 ≤ jinThreeV₂ :=
  le_trans (by norm_num) jinThreeV₂_mem.1.le

theorem jinThreeV₂_lt_top : jinThreeV₂ < jinThreeθ₁.v :=
  show jinThreeV₂ < 15699 / 10000 by linarith [jinThreeV₂_mem.2]

theorem triangularInfLaw_isLaw : ReserveBuyer.equalRevenue.IsLaw triangularInfLaw :=
  fun _ ht => ⟨triangularInfLaw_real_Iic ht, triangularInfLaw_real_Iio ht⟩

theorem jinThree_anonymousReserveRevenue_eq {r : ℝ} (hr : 0 ≤ r) :
    anonymousReserveRevenue jinThreeLaws r =
      ENNReal.ofReal (∫ b, reserveReceipt r b ∂Measure.pi jinThreeLaws) :=
  anonymousReserveRevenue_eq_ofReal_integral jinThreeLaws jinThree_price_le hr

/-- The reserve `v₁` earns `1`. -/
theorem jinThree_anonymousReserveRevenue_v₁ :
    anonymousReserveRevenue jinThreeLaws (15699 / 10000) = 1 := by
  rw [jinThree_anonymousReserveRevenue_eq (by norm_num), jinThree_reserveRevenue_v₁,
    ENNReal.ofReal_one]

/-- The reserve `v₂` earns `1`. -/
theorem jinThree_anonymousReserveRevenue_v₂ :
    anonymousReserveRevenue jinThreeLaws jinThreeV₂ = 1 := by
  rw [jinThree_anonymousReserveRevenue_eq jinThreeV₂_nonneg, jinThree_reserveRevenue_v₂,
    ENNReal.ofReal_one]

private theorem jinThree_benchmark_and_tail :
    anonymousReserveBenchmark jinThreeLaws = 1 ∧
      ∀ r, jinThreeθ₁.v < r → anonymousReserveRevenue jinThreeLaws r < 1 :=
  threeBuyer_anonymousReserveBenchmark_eq_one (ν := triangularInfLaw) (θ := jinThreeθ₁)
    (c := jinThreeV₂) triangularInfLaw_isLaw jinThreeV₂_nonneg jinThreeV₂_lt_top
    jinThree_anonymousReserveRevenue_v₁ jinThree_anonymousReserveRevenue_v₂

/-- **The best anonymous reserve revenue is exactly `1`.** -/
theorem jinThree_anonymousReserveBenchmark_eq :
    anonymousReserveBenchmark jinThreeLaws = ENNReal.ofReal 1 := by
  rw [ENNReal.ofReal_one]
  exact jinThree_benchmark_and_tail.1

/-- Above every top the reserve `r` earns `r / (r + 1)`: the second-highest value never exceeds
`r`, but the equal-revenue buyer still buys alone. -/
theorem jinThree_anonymousReserveRevenue_of_gt_top {r : ℝ} (hr : 15699 / 10000 < r) :
    anonymousReserveRevenue jinThreeLaws r = ENNReal.ofReal (r / (r + 1)) :=
  anonymousReserveRevenue_eq_of_lt_tops_of_unique
    (threeBuyer_isLaw (θ := jinThreeθ₁) triangularInfLaw_isLaw jinThreeV₂_nonneg) (i₀ := 0) rfl
    threeBuyer_equalRevenue_unique (by linarith) fun v hv => by
      rw [threeBuyer_reserveTops] at hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact hr
      · linarith [jinThreeV₂_mem.2]

/-- Every reserve above `v₁` earns strictly less than the benchmark `1`. -/
theorem jinThree_anonymousReserveRevenue_lt_one {r : ℝ} (hr : 15699 / 10000 < r) :
    anonymousReserveRevenue jinThreeLaws r < 1 :=
  jinThree_benchmark_and_tail.2 r hr

end MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
