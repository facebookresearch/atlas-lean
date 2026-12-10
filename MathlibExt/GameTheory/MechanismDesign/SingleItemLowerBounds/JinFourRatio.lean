/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.SingleItemLowerBounds.JinOptimal
public import MathlibExt.GameTheory.MechanismDesign.SingleItemLowerBounds.JinFourReserveBenchmark

@[expose] public section

/-! # The OPT versus AR ratio in Jin et al.'s four-buyer instance

Jin, Lu, Tang and Xiao report `OPT ≈ 2.1596` and `AR ≈ 1.0000` for their four-buyer instance.
With the optimal-revenue supremum `jinFourSPM` (`jinFour_isLUB_optimalRevenue`, the exact
rational `539901330301 / 250000000000`) and the anonymous reserve benchmark identified as the
revenue of the reserve `v₃ = 0.7231` (`jinFour_anonymousReserveBenchmark_eq`), whose value lies
in `(1.0000063, 1.0000064)` (`jinFour_reserveRevenue_v₃_mem`), this file proves:

* `jinFour_optimal_div_reserveBenchmark_mem`: the ratio of the supremum to the benchmark lies
  in `(2.159591, 2.159592)`, strictly inside the rounding cell `(2.15955, 2.15965)` of the
  published `2.1596` (`jinFour_optimal_div_reserveBenchmark_round`);
* `jinFour_optimal_ratio_sharp`: every admissible mechanism (`IsBayesianAdmissible`) earns at
  most `2.159592` times the benchmark, and some admissible mechanism earns more than `2.159591`
  times it.

The supremum is a least upper bound over the admissible class; whether some admissible
mechanism attains it is not established here.

Source: Y. Jin, P. Lu, Z. G. Tang and T. Xiao, "Tight revenue gaps among simple mechanisms",
*SIAM Journal on Computing*, doi:10.1137/19M126178X; §5, Theorem 3 of the author version,
arXiv:1804.00480v2 (2020).
-/

open Set MeasureTheory
open scoped ENNReal

namespace MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

/-- In the four-buyer instance `jinFourLaws`, the expected revenue of posting anonymous reserve
`v₃ = 7231 / 10000` is strictly positive. -/
theorem jinFour_reserveRevenue_v₃_pos :
    0 < ∫ b, reserveReceipt (7231 / 10000) b ∂Measure.pi jinFourLaws :=
  lt_trans (by norm_num) jinFour_reserveRevenue_v₃_mem.1

/-- In the four-buyer instance `jinFourLaws`, the ratio of the optimal-revenue supremum
`jinFourSPM` to the expected revenue of the reserve `v₃ = 7231 / 10000` lies in `(2.159591,
2.159592)`. -/
theorem jinFour_optimal_div_reserve_mem :
    jinFourSPM / ∫ b, reserveReceipt (7231 / 10000) b ∂Measure.pi jinFourLaws ∈
      Ioo (2159591 / 1000000) (2159592 / 1000000) := by
  have h := jinFour_reserveRevenue_v₃_mem
  have hA := jinFour_reserveRevenue_v₃_pos
  have hS : jinFourSPM = 539901330301 / 250000000000 := rfl
  rw [mem_Ioo, lt_div_iff₀ hA, div_lt_iff₀ hA, hS]
  exact ⟨by linarith [h.2], by linarith [h.1]⟩

/-- **OPT / AR in the four-buyer instance.** In the four-buyer instance `jinFourLaws`, the ratio
of the optimal-revenue supremum `jinFourSPM` to `(anonymousReserveBenchmark jinFourLaws).toReal`
lies strictly in `(2159591 / 1000000, 2159592 / 1000000)`.

Source: Y. Jin, P. Lu, Z. G. Tang and T. Xiao, "Tight revenue gaps among simple mechanisms",
*SIAM J. Comput.* 49(5) (2020), 927–958 (doi:10.1137/19M126178X); arXiv:1804.00480v2, §5, proof
of Theorem 3 (the reported four-buyer instance and `OPT ≈ 2.1596`, `AR ≈ 1.0000`). The strict
two-sided interval `(2.159591, 2.159592)` is derived here for the exact rational parameters of
`jinFourLaws`. -/
theorem jinFour_optimal_div_reserveBenchmark_mem :
    jinFourSPM / (anonymousReserveBenchmark jinFourLaws).toReal ∈
      Ioo (2159591 / 1000000) (2159592 / 1000000) := by
  rw [jinFour_anonymousReserveBenchmark_eq,
    ENNReal.toReal_ofReal jinFour_reserveRevenue_v₃_pos.le]
  exact jinFour_optimal_div_reserve_mem

/-- In the four-buyer instance `jinFourLaws`, `jinFourSPM / (anonymousReserveBenchmark
jinFourLaws).toReal` lies strictly inside the four-decimal rounding cell `(2.15955, 2.15965)` of
`2.1596`.

Source: Y. Jin, P. Lu, Z. G. Tang and T. Xiao, "Tight revenue gaps among simple mechanisms",
*SIAM J. Comput.* 49(5) (2020), 927–958 (doi:10.1137/19M126178X); arXiv:1804.00480v2, §5, proof
of Theorem 3 (the reported approximation `2.1596`). The strict rounding interval is derived here
for the exact rational parameters of `jinFourLaws`. -/
theorem jinFour_optimal_div_reserveBenchmark_round :
    jinFourSPM / (anonymousReserveBenchmark jinFourLaws).toReal ∈
      Ioo (215955 / 100000) (215965 / 100000) := by
  have h := jinFour_optimal_div_reserveBenchmark_mem
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- **Sharp OPT/AR ratio bounds for mechanisms in the four-buyer instance.** In `jinFourLaws`,
every mechanism `(p, x)` satisfying `IsBayesianAdmissible jinFourLaws p x` has `ENNReal.ofReal`
of its expected total payment at most `ENNReal.ofReal (2159592 / 1000000) *
anonymousReserveBenchmark jinFourLaws`, and there exists an `IsBayesianAdmissible jinFourLaws`
mechanism whose `ENNReal.ofReal` expected total payment strictly exceeds `ENNReal.ofReal
(2159591 / 1000000) * anonymousReserveBenchmark jinFourLaws`.

Source: Y. Jin, P. Lu, Z. G. Tang and T. Xiao, "Tight revenue gaps among simple mechanisms",
*SIAM J. Comput.* 49(5) (2020), 927–958 (doi:10.1137/19M126178X); arXiv:1804.00480v2, §5, proof
of Theorem 3 (the reported four-buyer instance). The upper bound for every Bayesian-admissible
mechanism and the strict lower witness are derived here from `jinFour_isLUB_optimalRevenue` and
`jinFour_anonymousReserveBenchmark_eq` for this law. -/
theorem jinFour_optimal_ratio_sharp :
    (∀ p x, IsBayesianAdmissible jinFourLaws p x →
      ENNReal.ofReal (∫ t, ∑ j, x t j ∂Measure.pi jinFourLaws) ≤
        ENNReal.ofReal (2159592 / 1000000) * anonymousReserveBenchmark jinFourLaws) ∧
      ∃ p x, IsBayesianAdmissible jinFourLaws p x ∧
        ENNReal.ofReal (2159591 / 1000000) * anonymousReserveBenchmark jinFourLaws <
          ENNReal.ofReal (∫ t, ∑ j, x t j ∂Measure.pi jinFourLaws) := by
  have h := jinFour_optimal_div_reserve_mem
  have hA := jinFour_reserveRevenue_v₃_pos
  rw [mem_Ioo, lt_div_iff₀ hA, div_lt_iff₀ hA] at h
  rw [jinFour_anonymousReserveBenchmark_eq]
  constructor
  · intro p x hM
    rw [← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal ((jinFour_optimalRevenue_le hM).trans h.2.le)
  · obtain ⟨_, ⟨p, x, hM, hR⟩, hlt⟩ := jinFour_isLUB_optimalRevenue.exists_between h.1
    refine ⟨p, x, hM, ?_⟩
    rw [hR, ← ENNReal.ofReal_mul (by norm_num)]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (mul_nonneg (by norm_num) hA.le)).mpr hlt.1

end MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
