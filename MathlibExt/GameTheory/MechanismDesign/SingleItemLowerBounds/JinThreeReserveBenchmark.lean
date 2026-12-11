/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.AnonymousReserveTops
public import MathlibExt.GameTheory.MechanismDesign.SingleItemLowerBounds.JinThreeReserve

@[expose] public section

/-! # The best anonymous reserve revenue in Jin et al.'s three-buyer instance

The three buyers of Jin, Lu, Tang and Xiao's instance (`jinThreeLaws`) are an equal-revenue buyer
`TRI(∞)`, a triangular buyer with top value `v₁ = 1.5699` and `q₁ = 1 / v₁²`, and a buyer with
the fixed value `v₂ = jinThreeV₂`. The paper chooses `v₁ ≈ 1.5699` and takes `v₂` to be the root
of its reserve equation, `v₂ ≈ 0.8399`; here `v₁` is that printed decimal taken as exact, and
`jinThreeV₂` is a root chosen in the bracket `(0.83985, 0.83995)` (`exists_jinThreeRoot`).
Uniqueness of the root is neither proved nor used. Both finite tops earn exactly `1`
(`jinThree_reserveRevenue_v₁`, `jinThree_reserveRevenue_v₂`), so by the location theorem for
such buyers (Lemma 9 extended to point masses and one limiting buyer,
`anonymousReserveBenchmark_eq_tops_max_one`, and the receipt above every top,
`anonymousReserveRevenue_eq_of_lt_tops_of_unique`):

* `jinThree_anonymousReserveBenchmark_eq`: the anonymous reserve benchmark, the supremum over
  every reserve `r ≥ 0`, is exactly `1`;
* `jinThree_anonymousReserveRevenue_v₁`, `jinThree_anonymousReserveRevenue_v₂`: it is attained at
  both finite tops;
* `jinThree_anonymousReserveRevenue_of_gt_top`, `jinThree_anonymousReserveRevenue_lt_one`:
  strictly above `v₁` the second-highest value almost surely does not exceed the reserve
  (`jinThree_secondTail_eq_zero`), so almost surely the equal-revenue buyer is the only possible
  winner. It accepts `r` with probability `1 / (r + 1)` (the shifted equal-revenue law, not the
  classical Pareto law), so the expected receipt is `r / (r + 1)`, strictly less than `1`.

This is the statement `AR = 1` in the proof of Theorem 3 of Jin et al. The paper also writes
`AR(v₀) = AR(∞) = 1` for the limiting buyer; here that is the limit of `r / (r + 1)` as
`r → ∞`, which no reserve strictly above the greatest finite top `v₁` attains. The global
maximum `1` itself is attained, at both finite tops.

Source: Y. Jin, P. Lu, Z. G. Tang and T. Xiao, "Tight revenue gaps among simple mechanisms",
*SIAM Journal on Computing*, doi:10.1137/19M126178X; §5, proof of Theorem 3, and Lemma 9 (proof
in Appendix E) of the author version arXiv:1804.00480v2 (2020).
-/

open MeasureTheory Set
open scoped ENNReal

namespace MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

open ReserveBuyer

theorem jinThreeV₂_nonneg : 0 ≤ jinThreeV₂ :=
  le_trans (by norm_num) jinThreeV₂_mem.1.le

theorem jinThreeV₂_lt_top : jinThreeV₂ < jinThreeθ₁.v :=
  show jinThreeV₂ < 15699 / 10000 by linarith [jinThreeV₂_mem.2]

theorem triangularInfLaw_isLaw : ReserveBuyer.equalRevenue.IsLaw triangularInfLaw :=
  fun _ ht => ⟨triangularInfLaw_real_Iic ht, triangularInfLaw_real_Iio ht⟩

/-- The kinds of the three buyers: `TRI(∞)`, the triangular buyer `jinThreeθ₁` and the point mass
at `v₂`. -/
noncomputable def jinThreeKinds : Fin 3 → ReserveBuyer :=
  ![equalRevenue, tri jinThreeθ₁, point jinThreeV₂]

theorem jinThree_isLaw : ∀ i, (jinThreeKinds i).IsLaw (jinThreeLaws i) := by
  intro i
  fin_cases i
  · exact triangularInfLaw_isLaw
  · rfl
  · exact ⟨jinThreeV₂_nonneg, rfl⟩

/-- The finite tops are `v₁` and `v₂`. -/
theorem jinThree_reserveTops : reserveTops jinThreeKinds = {15699 / 10000, jinThreeV₂} := by
  ext v
  simp only [reserveTops, Finset.mem_biUnion, Finset.mem_univ, true_and, Fin.exists_fin_succ,
    Fin.exists_fin_zero, jinThreeKinds, ReserveBuyer.tops, jinThreeθ₁]
  simp

theorem jinThree_equalRevenue_unique : ∀ j, jinThreeKinds j = equalRevenue → j = 0 := by
  intro j hj
  fin_cases j <;> simp_all [jinThreeKinds]

private theorem jinThree_reserveTops_nonneg : ∀ v ∈ reserveTops jinThreeKinds, 0 ≤ v := by
  intro v hv
  rw [jinThree_reserveTops] at hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl
  · norm_num
  · exact jinThreeV₂_nonneg

private theorem jinThree_lt_of_mem_tops {r : ℝ} (hr : 15699 / 10000 < r) :
    ∀ v ∈ reserveTops jinThreeKinds, v < r := by
  intro v hv
  rw [jinThree_reserveTops] at hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl
  · exact hr
  · exact jinThreeV₂_lt_top.trans hr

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

/-- **The best anonymous reserve revenue for the three-buyer product law is `1`.** This is the
supremum of the expected second-price receipts over all reserves `r ≥ 0`.

Source: Jin, Lu, Tang and Xiao, arXiv:1804.00480v2, §5, proof of Theorem 3 (`AR = 1`). Here
`v₁ = 15699/10000` and `v₂` is a chosen root in `(0.83985, 0.83995)`. -/
theorem jinThree_anonymousReserveBenchmark_eq :
    anonymousReserveBenchmark jinThreeLaws = ENNReal.ofReal 1 := by
  rw [ENNReal.ofReal_one, anonymousReserveBenchmark_eq_tops_max_one jinThree_isLaw
    jinThree_reserveTops_nonneg (i₀ := 0) rfl jinThree_equalRevenue_unique, jinThree_reserveTops,
    Finset.iSup_insert, Finset.iSup_singleton, jinThree_anonymousReserveRevenue_v₁,
    jinThree_anonymousReserveRevenue_v₂]
  simp

/-- Strictly above every finite top (`r > v₁`) the expected receipt of the reserve `r` is
`r / (r + 1)`: almost surely the equal-revenue buyer is the only possible winner, and it accepts
`r` with probability `1 / (r + 1)`. -/
theorem jinThree_anonymousReserveRevenue_of_gt_top {r : ℝ} (hr : 15699 / 10000 < r) :
    anonymousReserveRevenue jinThreeLaws r = ENNReal.ofReal (r / (r + 1)) :=
  anonymousReserveRevenue_eq_of_lt_tops_of_unique jinThree_isLaw (i₀ := 0) rfl
    jinThree_equalRevenue_unique (by linarith) (jinThree_lt_of_mem_tops hr)

/-- Every reserve strictly above `v₁` earns strictly less than the benchmark `1`. -/
theorem jinThree_anonymousReserveRevenue_lt_one {r : ℝ} (hr : 15699 / 10000 < r) :
    anonymousReserveRevenue jinThreeLaws r < 1 := by
  rw [jinThree_anonymousReserveRevenue_of_gt_top hr, ← ENNReal.ofReal_one,
    ENNReal.ofReal_lt_ofReal_iff one_pos, div_lt_one (by linarith)]
  linarith

end MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
